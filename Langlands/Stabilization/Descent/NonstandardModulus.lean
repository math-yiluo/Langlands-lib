import Langlands.Stabilization.Descent.NonstandardExponential
import Langlands.Stabilization.Descent.NonstandardPlaces

/-! # Cancellation of the dilation factors in the Lie discriminant -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Geometric Endoscopy.Weighted Local
open scoped Local GroupScheme.Lie.FieldLie Endoscopy.Weighted.RationalLie

variable {F : Type} [Field F] [NumberField F] {v : Place F}

/-- Dimension of the space on which the determinant is taken. -/
def orbitDimension (A : LocalPin v) (X : A.lie) : ℕ :=
  Module.finrank (AtPlace F v) (A.lie ⧸ LinearMap.ker (LieAlgebra.ad (AtPlace F v) A.lie X))

/-- The local half-discriminant with the same absolute value as `Orbit.value`. -/
def orbitFactor (A : LocalPin v) (X : A.lie) : ℝ :=
  Real.sqrt (modulus v (lieDiscriminant (AtPlace F v) X))

/-- The product formula and the two powers that enter VI.5.7. -/
def NonstandardModulusStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (q : ℚ), q ≠ 0 →
    (∀ w : InfinitePlace F, (Sum.inl w : Place F) ∈ V) →
    (∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V → IsScaleUnit v q) →
    (∏ v : V, modulus v.val (q : AtPlace F v.val)) = 1 ∧
    (∀ d : ℕ, (∏ v : V, modulus v.val ((q : AtPlace F v.val) ^ d)) = 1) ∧
    ∀ (P : Pins V) (X : LieFamily P) (d : ℕ), (∀ v, orbitDimension (P v) (X v) = d) →
      (∏ v : V, orbitFactor (P v) ((q : AtPlace F v.val) • X v)) =
        ∏ v : V, orbitFactor (P v) (X v)

end Langlands.Stabilization.Descent.Nonstandard
