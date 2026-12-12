import Langlands.Representation.RealReductive.ComplexTwistedWeylLocalSectionStatement
import Langlands.Representation.RealReductive.UnitaryCartan.LieStructure
import Langlands.LinearAlgebra.FixedSpaceBilinearSplitting

/-! # Inverting the regular twisted conjugation chart -/

noncomputable section

namespace Langlands.RealReductive

open Filter Langlands.LinearAlgebra Langlands.LinearLieGroup Langlands.Shimura
open Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula TwistedWeyl
open LinearMap NormedSpace
open scoped ContDiff Matrix.Norms.L2Operator Matrix _root_.Topology

set_option autoImplicit false

variable {n : ℕ}

local notation "A" => MatrixAlgebra n
local notation "G" => ComplexGroup n
local notation "κ" => compactInvolution n
local notation "K" => AlgebraInvolution.unitary (compactInvolution n)

private theorem split_compactTwist (a : G) (ha : a ∈ K) :
    IsCompl (range (-((κ).twistLinear a) - LinearMap.id))
      (ker (-((κ).twistLinear a) - LinearMap.id)) := by
  let L := -((κ).twistLinear a)
  let D := L - LinearMap.id
  let B := (productTraceForm Unit n).comp LinearMap.id (κ).linear
  have hAnis (X : A) (hX : B X X = 0) : X = 0 := by
    change productTraceForm Unit n X ((κ) X) = 0 at hX
    rw [compactInvolution_apply_eq_star] at hX
    exact eq_zero_of_productTraceForm_conjTranspose hX
  have hStar (X Y : A) : productTraceForm Unit n (star X) Y =
      productTraceForm Unit n X (star Y) := by
    simp only [productTraceForm_apply]
    apply Finset.sum_congr rfl
    intro i _
    change (Matrix.trace ((X i)ᴴ * Y i)).re = (Matrix.trace (X i * (Y i)ᴴ)).re
    calc
      _ = (Matrix.trace (((Y i)ᴴ * X i)ᴴ)).re := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = _ := by
        rw [Matrix.trace_conjTranspose, Matrix.trace_mul_comm ((Y i)ᴴ) (X i)]
        rfl
  have hConjStar (X : A) : star ((a : A) * X * (a⁻¹ : G).val) =
      (a : A) * star X * (a⁻¹ : G).val := by
    have hs := (mem_compactUnitary_iff_star a).mp ha
    simp only [star_mul, ← Units.coe_star, star_inv, hs, inv_inv, mul_assoc]
  have hB (X Y : A) : B (L X) (L Y) = B X Y := by
    change productTraceForm Unit n (-((κ).twistLinear a X)) ((κ) (-((κ).twistLinear a Y))) =
      productTraceForm Unit n X ((κ) Y)
    rw [map_neg, compactInvolution_apply_eq_star, compactInvolution_apply_eq_star]
    simp only [compactTwistLinear_apply, star_neg, hConjStar, star_star, map_neg,
      LinearMap.neg_apply, neg_neg]
    rw [productTraceForm_conj Unit n, hStar]
  apply (Submodule.isCompl_iff_disjoint _ _ D.finrank_range_add_finrank_ker.ge).mpr
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨X, rfl⟩ hX
  have hFix : L (D X) = D X := sub_eq_zero.mp hX
  apply hAnis
  change B (L X - X) (D X) = 0
  rw [map_sub, LinearMap.sub_apply, ← hFix, hB, hFix, sub_self]

private theorem exp_linear_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] A) : HasFDerivAt (fun v => exp (L v)) L 0 := by
  have h : HasFDerivAt (exp : A → A) (1 : A →L[ℝ] A) (L 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)
  exact (h.comp 0 L.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)

set_option maxHeartbeats 600000 in
variable (n) in
theorem complexTwistedWeylLocalSection : ComplexTwistedWeylLocalSectionStatement n := by
  intro a ha hr U hU
  let L := -((κ).twistLinear a)
  let D := L - LinearMap.id
  let V := range D × ker D
  have hD : IsCompl (range D) (ker D) := split_compactTwist a ha
  let e₀ : V ≃ₗ[ℝ] A := rangeKerSliceEquiv D hD
  let : FiniteDimensional ℝ V := Module.Finite.of_injective e₀.toLinearMap e₀.injective
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  let X : V →L[ℝ] A := (range D).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _)
  let Y : V →L[ℝ] A := (ker D).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _)
  let LX : V →L[ℝ] A := L.toContinuousLinearMap.comp X
  let Φ (v : V) : A := exp (-X v) * exp (Y v) * exp (LX v)
  let e : V ≃L[ℝ] A := e₀.toContinuousLinearEquiv
  have hSmooth (M : V →L[ℝ] A) : ContDiff ℝ ∞ (fun v => exp (M v)) :=
    (Langlands.LinearLieGroup.contDiff_exp A).comp M.contDiff
  have hΦ : ContDiffAt ℝ ∞ Φ 0 :=
    (((hSmooth (-X)).mul (hSmooth Y)).mul (hSmooth LX)).contDiffAt
  have hd : HasFDerivAt Φ e.toContinuousLinearMap 0 := by
    refine (((exp_linear_zero (-X)).fun_mul' (exp_linear_zero Y)).fun_mul'
      (exp_linear_zero LX)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    change _ = rangeKerSliceEquiv D hD v
    rw [rangeKerSliceEquiv_apply]
    simp only [_root_.add_apply, _root_.neg_apply, _root_.smul_apply, op_smul_eq_mul, smul_eq_mul, map_zero,
      exp_zero, one_mul, mul_one]
    change L (X v) + (Y v + -X v) = (L (X v) - X v) + Y v
    abel
  have hΦ0 : Φ 0 = 1 := by simp [Φ]
  let ψ := hΦ.toOpenPartialHomeomorph Φ hd (by simp)
  have hψd : ContDiffAt ℝ ∞ ψ.symm 1 := by
    rw [← hΦ0]
    exact hΦ.to_localInverse hd (by simp)
  have hψ0 : ψ.symm 1 = 0 := by
    rw [← hΦ0]
    exact hΦ.localInverse_apply_image hd (by simp)
  have h1 : (1 : A) ∈ ψ.target := hΦ0 ▸ hΦ.image_mem_toOpenPartialHomeomorph_target hd (by simp)
  let param (v : V) : squareTorus a :=
    ⟨expUnit A (Y v), (isExpLieAlgebra_squareTorus ha hr).expUnit_mem _ (by
      change (Y v : A) + (κ).twistLinear a (Y v) = 0
      have h := (mem_ker.mp v.2.2 : D (Y v) = 0)
      change -((κ).twistLinear a (Y v)) - Y v = 0 at h
      exact neg_eq_zero.mp (by simpa only [neg_add_rev, ← sub_eq_add_neg] using h))⟩
  have hParam : Continuous param := ((continuous_expUnit A).comp Y.continuous).subtype_mk _
  have hParam0 : param 0 = 1 := by
    apply Subtype.ext
    apply Units.ext
    change exp (Y 0) = 1
    rw [map_zero, exp_zero]
  let q (Z : A) : A := Z * (a⁻¹ : G).val
  have hq : ContDiff ℝ ∞ q := contDiff_id.mul contDiff_const
  have hqa : q a.val = 1 := a.val_inv
  let p (Z : A) := exp (Y (ψ.symm (q Z)))
  refine ⟨p, ?_, ?_, ?_⟩
  · change exp (Y (ψ.symm (q a.val))) = 1
    rw [hqa, hψ0, map_zero, exp_zero]
  · have hs : ContDiffAt ℝ ∞ ψ.symm (q a.val) := hqa.symm ▸ hψd
    exact (hSmooth Y).contDiffAt.comp _ (hs.comp _ hq.contDiffAt)
  have hv : Tendsto (fun g : G => q g.val) (𝓝 a) (𝓝 1) :=
    hqa ▸ (hq.continuous.comp Units.continuous_val).continuousAt
  have hW : ∀ᶠ g : G in 𝓝 a, q g.val ∈ ψ.target := hv (ψ.open_target.mem_nhds h1)
  have hψt : Tendsto ψ.symm (𝓝 (1 : A)) (𝓝 (0 : V)) := by
    rw [← hψ0]
    exact ψ.continuousAt_symm h1
  have hpt : Tendsto param (𝓝 (0 : V)) (𝓝 (1 : squareTorus a)) := by
    rw [← hParam0]
    exact hParam.continuousAt
  have hU' : ∀ᶠ g : G in 𝓝 a, param (ψ.symm (q g.val)) ∈ U :=
    (hpt.comp (hψt.comp hv)).eventually hU
  filter_upwards [hW, hU'] with g hg hparam
  let v := ψ.symm (q g.val)
  refine ⟨param v, hparam, rfl, expUnit A (X v), Subgroup.mem_top _, ?_⟩
  apply Units.ext
  have hEq : Φ v = q g.val := ψ.right_inv hg
  have hExp : exp (LX v) = a.val * exp (-star (X v)) * (a⁻¹ : G).val := by
    let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
    change exp (-((κ).twistLinear a (X v))) = _
    rw [compactTwistLinear_apply, ← neg_mul, ← mul_neg, NormedSpace.exp_units_conj]
  have hθ : (((κ).inverseUnits (expUnit A (X v))) : A) = exp (-star (X v)) := by
    rw [compactInverseUnits_apply, Units.coe_star, coe_expUnit_inv, star_exp, star_neg]
  change ((expUnit A (X v))⁻¹ : G).val * (exp (Y v) * a.val) *
    ((κ).inverseUnits (expUnit A (X v))).val = g.val
  rw [coe_expUnit_inv, hθ]
  calc
    _ = Φ v * a.val := by
      change _ = (exp (-X v) * exp (Y v) * exp (LX v)) * a.val
      rw [hExp]
      simp only [mul_assoc, Units.inv_mul, mul_one]
    _ = g.val := by
      rw [hEq]
      simpa only [q, inv_inv] using Units.mul_inv_cancel_right g.val a⁻¹

end Langlands.RealReductive
