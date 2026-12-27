import Langlands.Stabilization.Descent.NonstandardSlices

/-! # Testing the nonstandard comparison on exponential extensions -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Local Endoscopy.Nonstandard
open scoped TensorProduct Local

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {A B : Pinned F} {P Q : Pins V}

/-- Local nonstandard triples and the measures used on both groups. -/
structure Comparison (P Q : Pins V) where
  triple : ∀ v, Triple (P v) (Q v)
  dg : Measures P
  dh : Measures Q
  data : ∀ v, Data (triple v) (dg v) (dh v)

namespace Comparison

variable (D : Comparison P Q)

abbrev first (v : V) : Rows (P v) := ⟨(D.data v).left.Index, (D.data v).left.orbital⟩
abbrev second (v : V) : Rows (Q v) := ⟨(D.data v).right.Index, (D.data v).right.orbital⟩

abbrev Maps := ∀ v, nilSpaces D.first v ≃ₗ[ℂ] nilSpaces D.second v

def Identifies (j : D.Maps) : Prop := ∀ v, (D.data v).NilIdentifies (j v)

def transport (j : D.Maps) : NilTensor D.first →ₗ[ℂ] NilTensor D.second :=
  PiTensorProduct.map fun v => (j v).toLinearMap

def matching (f : TestFamily P) (g : TestFamily Q) : Prop :=
  ∀ v, Matches (D.triple v) (D.dg v) (D.dh v) (f v) (g v)

structure LocalConditions : Prop where
  transfer : ∀ v, BothWays (D.triple v) (D.dg v) (D.dh v)
  parameters : ∀ v, ∃ p q, CommonParameter (D.triple v) (D.dg v) (D.dh v) p q

variable {U : Ordinary.{u} A V} {W : Ordinary.{u} B V} (C : Chart U P) (E : Chart W Q)

/-- Comparison of the evaluations of the untwisted coefficients on the
group tests extending two matching families of Lie algebra tests. -/
def EqualOnMatches : Prop :=
  ∀ f g, D.matching f g → ∀ φ ψ, C.Extends f φ → E.Extends g ψ →
    C.value D.dg φ = E.value D.dh ψ

/-- Correspondence by the product of the local nilpotent isomorphisms. -/
def Correspond : Prop :=
  ∃ (j : D.Maps) (x : NilTensor D.first), D.Identifies j ∧
    C.Realizes D.first D.dg x ∧ E.Realizes D.second D.dh (D.transport j x)

end Comparison

/-- With a realization on the first side, testing on matches is equivalent
to tensor correspondence and implies finite stable slices on the second side. -/
def NonstandardComparisonStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (A B : Pinned F) (V : Finset (Place F))
    (U : Ordinary.{u} A V) (W : Ordinary.{u} B V) (P Q : Pins V)
    (C : Chart U P) (E : Chart W Q) (D : Comparison P Q),
    D.LocalConditions → C.GermConditions → E.GermConditions →
    (∀ H, C.Represents D.dg H → FiniteSlices D.first H) →
    (∃! j, D.Identifies j) ∧ (∃! x, C.Realizes D.first D.dg x) ∧
    (D.Correspond C E ↔ D.EqualOnMatches C E) ∧
    (D.EqualOnMatches C E → (∃! y, E.Realizes D.second D.dh y) ∧
      ∀ H, E.Represents D.dh H → FiniteSlices D.second H)

end Langlands.Stabilization.Descent.Nonstandard
