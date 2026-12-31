import Langlands.Stabilization.Local.TestedPlaces
import Langlands.Stabilization.Local.UniformExtension
import Langlands.Global.AdelicFunctoriality.FinitePlaceDegreeTransfer

/-! # The split fibre in MW X.3.7 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 4500
open Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped NumberField.LiesOver Langlands.Global.AdelicFunctoriality.FiniteExtension Classical

namespace Langlands.Stabilization.Local.SplitReduction
open TestedPlaces
universe v w v' w' u

variable {F : Type} [Field F] [NumberField F] (A : Data.{v,w,v',w',u} F)

/-- Prescriptions at the finite places of an enlarged level and at infinity.
Use the trivial local extension at the distinguished place. -/
structure Prescription (i : A.Index) where
  d : ℕ
  S : Finset (FinitePlace F)
  level : A.V ⊆ S
  E : ↥S → Type
  [ef : ∀ s, Field (E s)]
  [ea : ∀ s, Algebra (FiniteCompletion F s.val) (E s)]
  [ed : ∀ s, FiniteDimensional (FiniteCompletion F s.val) (E s)]
  [eg : ∀ s, IsGalois (FiniteCompletion F s.val) (E s)]
  D : InfinitePlace F → Type
  [df : ∀ z, Field (D z)]
  [da : ∀ z, Algebra (InfiniteCompletion F z) (D z)]
  [dd : ∀ z, FiniteDimensional (InfiniteCompletion F z) (D z)]
  [dg : ∀ z, IsGalois (InfiniteCompletion F z) (D z)]
  finite : ∀ s, Module.finrank (FiniteCompletion F s.val) (E s) ≤ d
  infinite : ∀ z, Module.finrank (InfiniteCompletion F z) (D z) ≤ d
  trivialFinite : ∀ j : ↥A.V, i = .inr j →
    let s : ↥S := ⟨j.val, level j.property⟩
    Nonempty (E s ≃ₐ[FiniteCompletion F s.val] FiniteCompletion F s.val)
  trivialInfinite : ∀ z, i = .inl z →
    Nonempty (D z ≃ₐ[InfiniteCompletion F z] InfiniteCompletion F z)

attribute [instance] Prescription.ef Prescription.ea Prescription.ed Prescription.eg
  Prescription.df Prescription.da Prescription.dd Prescription.dg

variable {A} {i : A.Index}

def Realized (P : Prescription A i) (K : Type) [Field K] [NumberField K] [Algebra F K] : Prop :=
  Module.finrank F K ≤ P.d.factorial ∧
  (∀ s : ↥P.S, ∀ q : FinitePlacesAbove K s.val,
    Nonempty (FiniteCompletion K q.val ≃ₐ[FiniteCompletion F s.val] P.E s)) ∧
  ∀ z, ∀ q : InfinitePlacesAbove K z,
    Nonempty (InfiniteCompletion K q.val ≃ₐ[InfiniteCompletion F z] P.D z)

variable (A) (K : Type) [Field K] [NumberField K] [Algebra F K]

def Above : A.Index → Type
  | .inl z => InfinitePlacesAbove K z
  | .inr j => FinitePlacesAbove K j.val

instance (i : A.Index) : Fintype (Above A K i) := by
  cases i <;> unfold Above <;> infer_instance

def place : ∀ i : A.Index, Above A K i → Place K
  | .inl _, q => .inl q.val
  | .inr _, q => .inr q.val

def atPlace : A.Index → Place F
  | .inl z => .inl z
  | .inr j => .inr j.val

variable {A K}

/-- Compatibility of two tested systems over the distinguished place.
The equalities elsewhere concern individual weighted integrals. -/
structure Comparison (A : Data.{v,w,v',w',u} F) (i : A.Index) (B : Data.{v,w,v',w',u} K) where
  lift : Above A K i ↪ B.Index
  lies : ∀ q, atPlace B (lift q) = place A K i q
  scale : Above A K i → ℂˣ
  ordinary : ∀ q, B.ordinary (lift q) = (scale q : ℂ) * A.ordinary i
  changed : ∀ q, B.changed (lift q) = (scale q : ℂ) * A.changed i
  away : ∀ j, j ∉ Set.range lift → B.Agrees j

def Statement : Prop :=
  UniformExtensionStatement.{0,0,0} →
  TestedPlaces.Statement.{v,w,v',w',u} → Inputs.{v,w,v',w',u} →
  ∀ {F : Type} [Field F] [NumberField F] (A : Data.{v,w,v',w',u} F) (i : A.Index)
    (P : Prescription A i),
    (∀ (K : Type) [Field K] [NumberField K] [Algebra F K] [IsGalois F K],
      Realized P K → ∃ B : Data.{v,w,v',w',u} K, Nonempty (Comparison A i B)) →
    (∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra F K) (_ : IsGalois F K),
      Realized P K ∧ Fintype.card (Above A K i) = Module.finrank F K ∧
      ∃ (B : Data.{v,w,v',w',u} K) (C : Comparison A i B),
        (∀ q, B.ratio (C.lift q) = A.ratio i) ∧
        (∑ j, B.ratio j) = (Module.finrank F K : ℂ) * A.ratio i ∧
        (Module.finrank F K : ℂ) * A.ratio i = 0) ∧
    A.ratio i = 0 ∧ A.changed i = 0

#check Realized
#check Comparison
#check Statement

end Langlands.Stabilization.Local.SplitReduction
