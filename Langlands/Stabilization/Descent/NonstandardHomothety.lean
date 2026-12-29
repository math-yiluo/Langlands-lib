import Langlands.Stabilization.Descent.NonstandardModulus

/-! # Homotheties of Lie tests and local orbital measures -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Geometric Endoscopy.Nonstandard Local
open scoped Local NNReal GroupScheme.Lie.FieldLie

/-- The factor on normalized integrals from the determinant and the inverse
of the change of centralizer measure. -/
def dilationFactor {F : Type} [Field F] [NumberField F] {v : Place F}
    (a : AtPlace F v) (d : ℕ) (r : ℝ≥0) : ℂ :=
  (Real.sqrt (modulus v (a ^ d)) : ℂ) * ((r⁻¹ : ℝ≥0) : ℂ)

/-- Pullback under the inverse homothety on test functions. The new orbit
uses the original centralizer measure multiplied by `r`. -/
def NonstandardHomothetyStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : Place F) (A : LocalPin v)
    (a : AtPlace F v), a ≠ 0 →
    ∃ e : tests A ≃ₗ[ℂ] tests A, (∀ f X, (e f).val X = f.val (a⁻¹ • X)) ∧
    ∀ (dg : AmbientHaar A) (Y : A.lie) (O : Orbit dg Y) (r : ℝ≥0), r ≠ 0 →
      ∃ (h : centralizerLie A Y = centralizerLie A (a • Y)) (P : Orbit dg (a • Y)),
        P.dV = r • O.dV.map (LinearEquiv.ofEq _ _ h) ∧
        ∀ f, P.value (e f) = dilationFactor (v := v) a (orbitDimension A Y) r * O.value f

end Langlands.Stabilization.Descent.Nonstandard
