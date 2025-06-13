universe u

set_option pp.fieldNotation false

namespace Basic
    structure Category where
        Object : Type u
        Morphism : Object -> Object -> Type

        -- Identity morphisms
        identity : Morphism x x

        -- Composition of morphisms
        composition : Morphism y z -> Morphism x y -> Morphism x z

        -- Category laws
        -- Left and right identities of composition
        identity_left : composition identity f = f
        identity_right : composition f identity = f
        -- Composition is associative
        composition_associative
            : composition f (composition g h) = composition (composition f g) h

    open Category

    structure Functor (c d : Category) where
        ObjectMap : Object c -> Object d
        MorphismMap : c.Morphism x y -> d.Morphism (ObjectMap x) (ObjectMap y)

        -- functors preserve identities
        identity
            : MorphismMap (@identity c x) = @identity d (ObjectMap x)
        -- functors preserve morphism composition
        composition
            : MorphismMap (c.composition f g)
                = d.composition (MorphismMap f) (MorphismMap g)

    structure RelativeMonad {C D : Category} (J : Functor C D) where
        T : C.Object -> D.Object

        -- η : J x -> T x
        η : D.Morphism (J.ObjectMap x) (T x)

        -- bind : (J x -> T y) -> (T x -> T y)
        bind
            :  D.Morphism (J.ObjectMap x) (T y)
            -> D.Morphism (T  x) (T y)

        -- bind ∘ η = id
        law1 : bind (@η x) = @identity D (T x)

        -- f : J x -> T y
        -- bind f ∘ η = f
        law2 {f : D.Morphism (J.ObjectMap x) (T y)}
            : D.composition (bind f) η = f

        -- bind (bind g ∘ f) = (bind g) ∘ (bind f)
        law3
            {f : D.Morphism (J.ObjectMap x) (T y)}
            {g : D.Morphism (J.ObjectMap y) (T z)}
            : bind (D.composition (bind g) f) = D.composition (bind g) (bind f)

    -- Skeletal finite sets
    inductive Fin : Nat → Type u where
        | zero : Fin (n+1)
        | suc : Fin n -> Fin (n+1)
end Basic

-- The category of sets
def SetCategory : Basic.Category := {
        Object := Type
        Morphism := λx y ↦ x -> y
        identity := id
        composition := λg f ↦ g ∘ f
        identity_left := rfl
        identity_right := rfl
        composition_associative := rfl
    }

-------------------------------------
-- The category of finite contexts --
-------------------------------------

-- Context size
def Con := Nat
-- Variables as de Bruijn indices with context size at type level
def Var := Basic.Fin

-- Definition of lambda terms inside Set
inductive Term : Nat -> Type where
    | var : Var n -> Term n
    | app : Term n -> Term n -> Term n
    | lam : Term (n+1) -> Term n

----------------------------------------------
-- Defining the category of finite contexts --
----------------------------------------------

namespace Rename
    -- Renaming of variables
    def Renaming m n := Var m → Var n

    -- Identity morphism on finite contexts
    def ident {n : Nat} : Renaming n n := id
    -- Morphism composition on finite contexts
    def comp {m o n : Nat} (g : Renaming o n) (f : Renaming m o) : Renaming m n := g ∘ f

    namespace Weakening
        -- Weakening of renamings
        def weaken (f : Renaming m n) : Renaming (Nat.succ m) (Nat.succ n)
            | Basic.Fin.zero => Basic.Fin.zero
            | Basic.Fin.suc n => Basic.Fin.suc (f n)

        namespace Theorems
            -- wk id = id
            theorem wkident {n:Nat} (i : Var (n.succ)) : weaken ident i = ident i :=
                by cases i <;> rfl

            -- wk (g ∘ f) = wk g ∘ wk f
            theorem wkcomp
                (g : Renaming o n) (f : Renaming m o) (i : Var (Nat.succ m))
                : weaken (comp g f) i = comp (weaken g) (weaken f) i
                := by cases i <;> rfl
        end Theorems
    end Weakening

    open Weakening
    open Weakening.Theorems

    -- Lifting a renaming from variables to terms
    def rename {m n : Nat} (f : Renaming m n) : Term m → Term n
        | (Term.var i) => Term.var (f i)
        | (Term.app t1 t2) => Term.app (rename f t1) (rename f t2)
        | (Term.lam t) => Term.lam (rename (weaken f) t)

    namespace Theorems
        -- rename (g ∘ f) = rename g ∘ rename f
        theorem rencomp {m o n : Nat} (g : Renaming o n) (f : Renaming m o) (t : Term m)
            : rename (Rename.comp g f) t = (rename g ∘ rename f) t :=
                match t with
                | Term.var i => by rfl
                | Term.app t1 t2  => by simp [rename, rencomp]
                | Term.lam t1 => by simp [rename, funext (wkcomp g f), rencomp]
    end Theorems
end Rename

open Rename

-- Category of finite contexts
def ContextCategory : Basic.Category := {
        Object := Con
        Morphism := Renaming
        identity := Rename.ident
        composition := Rename.comp
        identity_left := rfl
        identity_right := rfl
        composition_associative := rfl
    }

-- Functor between category of context sizes and Set category
def VarFunctor : Basic.Functor ContextCategory SetCategory := {
        ObjectMap := Var
        MorphismMap := id
        identity := rfl
        composition := rfl
    }

-------------------
-- Substitutions --
-------------------

namespace Substitution
    -- The type of a substitution
    def Substitution (m n : Con) : Type := Var m -> Term n

    -- Lifting a substitution, the equivalent of weakening for variables.
    def lift (f : Substitution m n) : Substitution (Nat.succ m) (Nat.succ n)
        | Basic.Fin.zero => Term.var Basic.Fin.zero
        | Basic.Fin.suc n => rename Basic.Fin.suc (f n)

    -- Substituting a variable into a term
    def substitute (f : Substitution m n) : Term m -> Term n
        | Term.var i => f i
        | Term.app t1 t2 => Term.app (substitute f t1) (substitute f t2)
        | Term.lam t => Term.lam (substitute (lift f) t)

    def ident : Substitution n n := Term.var
    def comp (g : Substitution o n) (f : Substitution m o)
            : Substitution m n
            := substitute g ∘ f

    namespace Theorems
        -- lift id = id
        theorem liftid {n:Nat} (t:Var n.succ) : lift Substitution.ident t = Substitution.ident t :=
            by cases t <;> rfl

        -- rename (wk g) ∘ lift = lift (rename g ∘ f)
        theorem renwklift
            (g : Renaming o n) (f : Substitution m o) (i : Var m.succ)
            : (rename (Weakening.weaken g) ∘ lift f) i = lift (rename g ∘ f) i
            := match i with
                | Basic.Fin.zero => by rfl
                | Basic.Fin.suc m => by
                    simp [lift]
                    have h : rename (Weakening.weaken g) (rename Basic.Fin.suc (f m))
                                = rename (Weakening.weaken g ∘ Basic.Fin.suc) (f m)
                                    := by symm; apply Rename.Theorems.rencomp
                    rw [h]
                    symm
                    have h: rename Basic.Fin.suc (rename g (f m)) = (rename Basic.Fin.suc ∘ rename g) (f m) := by
                        rw [Function.comp_apply]
                    rw [h, <-Rename.Theorems.rencomp]
                    congr

        -- rename g ∘ substitute f = substitute (rename g ∘ f)
        theorem rensub (g : Renaming o n) (f : Substitution m o) (t : Term m)
            : rename g (substitute f t) = substitute (rename g ∘ f) t
            := match t with
                | Term.var i => by rfl
                | Term.app t1 t2 => by simp [substitute, rename, rensub]
                | Term.lam t1 => by simp [substitute, rename, rensub, funext (renwklift g f)]

        -- lift g ∘ wk f = lift (g ∘ f)
        theorem liftwk
            (g : Substitution o n) (f : Renaming m o) (i : Var m.succ)
            : (lift g ∘ Weakening.weaken f) i = lift (g ∘ f) i := by cases i <;> rfl

        -- substitute g ∘ rename f = substitute (g ∘ f)
        theorem subren (g : Substitution o n) (f : Renaming m o) (t : Term m)
            : substitute g (rename f t) = substitute (g ∘ f) t
            := match t with
                | Term.var i => by rfl
                | Term.app t1 t2 => by simp [substitute, rename, subren]
                | Term.lam t1 => by simp [substitute, rename, subren, funext (liftwk g f)]

        -- lift (sub g ∘ f) = sub (lift g) ∘ (lift f)
        theorem liftcomp (g : Substitution o n) (f : Substitution m o) (i : Var (Nat.succ m))
            : lift (Substitution.comp g f) i = Substitution.comp (lift g) (lift f) i
            := match i with
                | Basic.Fin.zero => by rfl
                | Basic.Fin.suc i => by simp [Substitution.comp, lift, rensub, subren]; congr

        -- sub id = id
        theorem subid (t : Term n): substitute Substitution.ident t = SetCategory.identity t :=
            match t with
            | Term.var i => by rfl
            -- | Term.app t1 t2 => by simp [substitute, subid]; congr
            | Term.app t1 t2 => by
                simp [substitute]
                congr <;> apply subid
            | Term.lam t1 => by simp [substitute, funext liftid, subid]; congr

        -- sub (g ∘ f) = sub g ∘ sub f
        theorem subcomp
            {m o n:Nat} (g : Substitution o n) (f : Substitution m o)  (t : Term m)
            : substitute (Substitution.comp g f) t = (substitute g ∘ substitute f) t
            := match t with
                | Term.var i => by rfl
                | Term.app t1 t2 => by simp [substitute, subcomp]
                | Term.lam t1 => by simp [substitute, funext (liftcomp g f), subcomp]
    end Theorems
end Substitution

-- Definition of Term as a relative monad from the category of context sizes
def TermRelativeMonad : Basic.RelativeMonad VarFunctor := {
        T := Term
        η := Term.var
        bind := Substitution.substitute

        --- sub var = id
        law1 := funext Substitution.Theorems.subid

        -- sub f ∘ var = f
        law2 := rfl

        -- sub (sub g ∘ f) = sub g ∘ sub f
        law3 := funext (Substitution.Theorems.subcomp _ _)
    }
