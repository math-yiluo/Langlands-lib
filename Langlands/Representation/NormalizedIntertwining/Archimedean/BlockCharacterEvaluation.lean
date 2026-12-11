import Langlands.Group.InternalPolarFactors
import Langlands.Representation.NormalizedIntertwining.Archimedean.Basic

/-!
# Evaluation of a character vector in an archimedean block

The compact and infinitesimal character equations determine the function on the
whole group. Polar decomposition connects each group element to its compact factor.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Manifold ContDiff Matrix.Norms.Operator TensorProduct ComplexOrder

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear
open Langlands.Group.AlgebraicMatrixPowers (IsPolynomiallyDefined)
open Langlands.Group.InternalPolarFactors (exists_posDef_unitary_factors)

variable {F : Type} [RCLike F] {N : ℕ}

private abbrev G := Langlands.GeneralLinear N F
private abbrev Mat := Matrix (Fin N) (Fin N) F

/-- A compact-finite vector affording a smooth character of the group on the
compact and Lie actions is its value at the identity times that character. -/
def BlockCharacterEvaluationFor (F : Type) [RCLike F] : Prop :=
  ∀ (N : ℕ) (b : Block F N) (χ : Langlands.GeneralLinear N F →* ℂˣ) (v : b.KFinite),
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (fun g => (χ g : ℂ)) →
    (∀ k : Matrix.unitaryGroup (Fin N) F,
      b.gkRep k v = (χ (Unitary.toUnits k) : ℂ) • v) →
    (∀ X : Matrix (Fin N) (Fin N) F,
      b.gkLie (1 ⊗ₜ X) v = rightDerivative (matrixModel F N) X (fun g => (χ g : ℂ)) 1 • v) →
    ∀ g, v.val g = (χ g : ℂ) * v.val 1

private theorem segment_mul_unitary_isUnit (a k : G (F := F) (N := N)) (ha : a.val.PosDef) :
    segment ℝ k.val (a * k).val ⊆ {y | IsUnit y} := by
  rintro _ ⟨r, s, hr, hs, hrs, rfl⟩
  by_cases hr0 : r = 0
  · have hs1 : s = 1 := by linarith
    simp [hr0, hs1]
  by_cases hs0 : s = 0
  · have hr1 : r = 1 := by linarith
    simp [hr1, hs0]
  change IsUnit (r • k.val + s • (a.val * k.val))
  have hpos : (r • (1 : Mat (F := F) (N := N)) + s • a.val).PosDef :=
    (Matrix.PosDef.one.smul (lt_of_le_of_ne hr (Ne.symm hr0))).add
      (ha.smul (lt_of_le_of_ne hs (Ne.symm hs0)))
  convert hpos.isUnit.mul k.isUnit using 1
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]

private theorem ratio_eq_on_polar {v w : G (F := F) (N := N) → ℂ}
    (hv : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ v)
    (hw : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ w) (hv0 : ∀ g, v g ≠ 0)
    (hK : ∀ k : unitaryCompact F N, w k.val / v k.val = w 1 / v 1)
    (hLie : ∀ (X : Mat (F := F) (N := N)) g,
      rightDerivative (matrixModel F N) X w g * v g =
        w g * rightDerivative (matrixModel F N) X v g)
    (g : G (F := F) (N := N)) : w g / v g = w 1 / v 1 := by
  let ψ := fun y : Mat (F := F) (N := N) => unitsExtension w y * (unitsExtension v y)⁻¹
  have hder (x : G (F := F) (N := N)) :
      HasFDerivAt ψ (0 : Mat (F := F) (N := N) →L[ℝ] ℂ) x.val := by
    have hvx : unitsExtension v x.val ≠ 0 := by simpa only [unitsExtension_val] using hv0 x
    have hinv := (hasFDerivAt_inv' (𝕜 := ℝ) hvx).comp x.val
      (differentiableAt_unitsExtension hv x.isUnit).hasFDerivAt
    have hprod := (differentiableAt_unitsExtension hw x.isUnit).hasFDerivAt.mul hinv
    change HasFDerivAt ψ _ x.val at hprod
    refine hprod.congr_fderiv (ContinuousLinearMap.ext fun Y => ?_)
    have hY : x.val * ((x⁻¹ : G (F := F) (N := N)).val * Y) = Y := by
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    let X := (x⁻¹ : G (F := F) (N := N)).val * Y
    have hwX := rightDerivative_eq_fderiv hw X x
    have hvX := rightDerivative_eq_fderiv hv X x
    change x.val * X = Y at hY
    rw [hY] at hwX hvX
    have hDw : rightDerivative (matrixModel F N) X w x =
        w x * rightDerivative (matrixModel F N) X v x * (v x)⁻¹ := by
      rw [← div_eq_mul_inv, eq_div_iff (hv0 x)]
      exact hLie X x
    simp only [zero_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      neg_apply, ContinuousLinearMap.mulLeftRight_apply,
      Function.comp_apply, smul_eq_mul, unitsExtension_val, ← hwX, ← hvX, hDw]
    ring
  have htop : IsPolynomiallyDefined (⊤ : Subgroup (G (F := F) (N := N))) :=
    ⟨∅, by simp⟩
  obtain ⟨a, k, -, -, ha, hk, rfl⟩ :=
    exists_posDef_unitary_factors ⊤ htop (by simp) g (by simp)
  have hseg := segment_mul_unitary_isUnit a k ha
  have hD (y : Mat (F := F) (N := N)) (hy : y ∈ segment ℝ k.val (a * k).val) :
      HasFDerivWithinAt ψ (0 : Mat (F := F) (N := N) →L[ℝ] ℂ) (segment ℝ k.val (a * k).val) y := by
    have hU : IsUnit y := hseg hy
    rw [← hU.unit_spec]
    exact (hder hU.unit).hasFDerivWithinAt
  have hzero := (convex_segment k.val (a * k).val).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hD (C := 0) (by simp) (left_mem_segment ℝ k.val (a * k).val)
    (right_mem_segment ℝ k.val (a * k).val)
  have heq : ψ (a * k).val = ψ k.val :=
    sub_eq_zero.mp (by simpa only [zero_mul, norm_le_zero_iff] using hzero)
  have hkEq : ψ k.val = w 1 / v 1 := by
    simpa only [ψ, unitsExtension_val, div_eq_mul_inv] using hK ⟨k, hk⟩
  simpa only [ψ, unitsExtension_val, div_eq_mul_inv] using heq.trans hkEq

theorem blockCharacterEvaluation : BlockCharacterEvaluationFor F := by
  intro N b χ v hχ hK hLie g
  let φ : G (F := F) (N := N) → ℂ := fun x => (χ x : ℂ)
  have hφ0 : ∀ x, φ x ≠ 0 := fun x => (χ x).ne_zero
  have hφ1 : φ 1 = 1 := by simp [φ]
  have hK' (k : unitaryCompact F N) : v.val k.val / φ k.val = v.val 1 / φ 1 := by
    let κ : Matrix.unitaryGroup (Fin N) F := ⟨k.val.val, k.2⟩
    have he : Unitary.toUnits κ = k.val := Units.ext rfl
    have h := congrFun (congrArg Subtype.val (hK κ)) 1
    rw [Block.gkRep, kFiniteRep_apply_coe, he] at h
    change v.val (1 * k.val) = φ k.val * v.val 1 at h
    rw [one_mul] at h
    rw [h, hφ1, div_one, mul_comm, mul_div_cancel_right₀ _ (hφ0 _)]
  have hLie' (X : Mat (F := F) (N := N)) (x : G (F := F) (N := N)) :
      rightDerivative (matrixModel F N) X v.val x * φ x =
        v.val x * rightDerivative (matrixModel F N) X φ x := by
    have hv := congrFun (congrArg Subtype.val (hLie X)) x
    rw [Block.gkLie, kFiniteLie_one_tmul_apply_coe] at hv
    change rightDerivative (matrixModel F N) X v.val x =
      rightDerivative (matrixModel F N) X φ 1 * v.val x at hv
    have hφ := rightDerivative_mul_left_of_eq (F := F) (N := N) hχ
      (a := x) (c := φ x) (fun y => by simp [φ, map_mul, Units.val_mul]) X 1
    rw [mul_one] at hφ
    rw [hv, hφ]
    ring
  have h := ratio_eq_on_polar hχ (b.smooth _ v.2.1) hφ0 hK' hLie' g
  change v.val g / φ g = v.val 1 / φ 1 at h
  rw [hφ1, div_one, div_eq_iff (hφ0 g)] at h
  exact h.trans (mul_comm _ _)

end Langlands.NormalizedIntertwining.Archimedean
