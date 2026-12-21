import Langlands.Endoscopy.Weighted.ArthurWeight
import Langlands.LocalField.ResidueNormalization
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! # Split regular orbital coordinates and weight in SL₂ -/

open Matrix MeasureTheory Langlands.Endoscopy.Weighted
open scoped MatrixGroups

namespace Langlands.Stabilization.Ordinary.Local

universe u

/-- The two heights in the coordinate of the first diagonal character,
their Iwasawa laws, and the three factors of the regular orbital integrand.
The index `true` denotes the upper triangular Borel. -/
def SL2WeightFormula (F : Type u) [Field F] (v : F → ℝ) (r : F → F → ℝ)
    (K : Set SL(2, F)) (w : F → ℝ) : Prop :=
  let H := fun (b : Bool) (g : SL(2, F)) =>
    if b then -Real.log (r (g.val 1 0) (g.val 1 1))
    else Real.log (r (g.val 0 0) (g.val 0 1))
  (∀ g k, k ∈ K → ∀ b, H b (g * k) = H b g) ∧
  (∀ g : SL(2, F), g.val 1 0 = 0 → H true g = Real.log (v (g.val 0 0))) ∧
  (∀ g : SL(2, F), g.val 0 1 = 0 → H false g = Real.log (v (g.val 0 0))) ∧
  ∀ (a : F) (ha : a ≠ 0), a ≠ a⁻¹ →
    let γ := SpecialLinearGroup.diag2 a ha
    Real.sqrt (v ((1 - a ^ 2) * (1 - (a⁻¹) ^ 2))) = v (a - a⁻¹) ∧
    ∀ (x : F) (k : SL(2, F)), k ∈ K →
      let n : SL(2, F) := ⟨!![1, x; 0, 1], by simp [det_fin_two]⟩
      ((n * k)⁻¹ * γ * (n * k)).val =
        (k⁻¹).val * !![a, (a - a⁻¹) * x; 0, a⁻¹] * k.val ∧
      arthurWeight volume (fun b => -H b (n * k)) = w x

/-- Split SL₂ with Lebesgue measure in the indicated relative coordinate.
The compact subgroups are the integral and the special orthogonal matrices. -/
def SL2WeightStatement : Prop :=
  (∀ (F : Type u) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F],
    let v := LocalField.residueNormalizedAbsoluteValue F
    SL2WeightFormula F v (fun a b => max (v a) (v b))
      {k | ∀ i j, v (k.val i j) ≤ 1} (fun x => Real.log (max 1 (v x)))) ∧
  SL2WeightFormula ℝ (fun t => |t|) (fun a b => Real.sqrt (a ^ 2 + b ^ 2))
    {k | k.val * k.valᵀ = 1} (fun x => Real.log (1 + x ^ 2) / 2)

end Langlands.Stabilization.Ordinary.Local
