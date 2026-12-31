import Langlands.Stabilization.Descent.NonstandardNormalization
import Langlands.Stabilization.Descent.NonstandardIdentity
import Langlands.Stabilization.Descent.NonstandardRowsScale

/-! # A scalar global cocharacter map in a common chart -/

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Local Endoscopy.Nonstandard Endoscopy.Weighted
open scoped Local

universe u

variable {F : Type} [Field F] [NumberField F] {A : Pinned F} {T : Triple A A}
  {V : Finset (Place F)}

/-- A comparison using one ordinary coefficient, one chart and equal ambient measures. -/
structure SelfComparison (T : Triple A A) (V : Finset (Place F)) where
  U : Ordinary.{u} A V
  P : Pins V
  C : Chart U P
  D : Comparison P P
  specialize : ∀ v, ∃ s : Specialization T (D.triple v),
    s.first.group = C.identify v ∧ s.second.group = C.identify v
  haar : D.dh = D.dg
  localData : D.LocalConditions
  germ : C.GermConditions
  finite : ∀ H, C.Represents D.dg H → FiniteSlices D.first H

def SelfComparison.presentation (R : SelfComparison.{u} T V) : Presentation.{u} T V :=
  ⟨R.U, R.U, R.P, R.P, R.C, R.C, R.D, R.specialize, R.localData, R.germ, R.germ⟩

/-- A signed root test for scalar maps, localization of identity, and removal
of a scalar in common coordinates. -/
def NonstandardScalarIdentityStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (A : Pinned F) (T : Triple A A),
    (∀ q : ℚ, ((∀ y, q • T.j.push y = y) ↔ ∀ i, T.τ i = i ∧ q * T.b i = 1) ∧
      ((∀ y, q • T.j.push y = y) → Nonempty A.datum.I → 0 < q ∧
        ∀ V, GoodPlaces T V → ∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V → IsScaleUnit v q)) ∧
    ((∀ y, T.j.push y = y) → ∀ (v : Place F) (P : LocalPin v) (U : Triple P P)
      (s : Specialization T U), s.first.group = s.second.group → ∀ X, U.lieMap X = X) ∧
    ∀ (V : Finset (Place F)) (R : SelfComparison.{u} T V),
      ((∀ y, T.j.push y = y) → R.presentation.Conclusion) ∧
      (GoodPlaces T V → ∀ q : ℚ, (∀ y, q • T.j.push y = y) →
        ∀ k m : ℕ, (∀ v, RegularDimensions (R.P v) k m) →
          (∀ X : R.presentation.Rescaling, X.Normalized → X.q = q → q ≠ 1 → X.Geometric) →
          R.presentation.Conclusion)

end Langlands.Stabilization.Descent.Nonstandard
