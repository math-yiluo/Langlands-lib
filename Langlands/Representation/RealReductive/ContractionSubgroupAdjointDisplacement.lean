import Langlands.Analysis.ContractingEquivariantInverse
import Langlands.Representation.RealReductive.ContractionSubgroupExponentialHaar

/-! # The adjoint displacement of a contraction subgroup -/

noncomputable section

open Filter MeasureTheory NormedSpace Set
open scoped ContDiff Topology
open Langlands.LinearLieGroup

set_option autoImplicit false

namespace Langlands.RealReductive

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [FiniteDimensional ℝ A] {G : Subgroup Aˣ} (hG : IsClosed (G : Set Aˣ)) {q : Aˣ} (hq : q ∈ G)
  (h : lieSubmodule G hG) (hh : Commute (q : A) (h : A))

local notation "N" => contractionSubgroup G q
local notation "W" => lieSubmodule N (isClosed_contractionSubgroup hG q)

open private unitConjugation_mem_lieSubmodule from Langlands.Representation.RealReductive.IwasawaContraction
open private contractionLieConjugation contractionExp_contractionLieConjugation from
  Langlands.Representation.RealReductive.ContractionSubgroupExponentialHaar

omit [FiniteDimensional ℝ A] in
include hh in
private theorem unitConjugation_inv_qpow_fixed (m : ℕ) :
    unitConjugation (q ^ m)⁻¹ (h : A) = (h : A) := by
  have hcomm : Commute ((q ^ m : Aˣ) : A) (h : A) := by
    simpa only [Units.val_pow_eq_pow_val] using hh.pow_left m
  have hfix := unitConjugation_eq_self hcomm
  simpa only [hfix] using unitConjugation_inv_apply (q ^ m) (h : A)

omit [CompleteSpace A] [FiniteDimensional ℝ A] in
private theorem unitConjugation_displacement_conj {p q' : Aˣ} {z : A}
    (hz : unitConjugation p z = z) :
    unitConjugation p (unitConjugation q' z - z) =
      unitConjugation (MulAut.conj p q') z - z := by
  rw [map_sub, unitConjugation_comp, hz]
  have h : unitConjugation (MulAut.conj p q') (unitConjugation p z) = unitConjugation (p * q') z := by
    rw [unitConjugation_comp, MulAut.conj_apply, mul_assoc, inv_mul_cancel, mul_one]
  rw [hz] at h
  rw [h]

include hh in
private theorem unitConjugation_displacement_mem (n : N) :
    unitConjugation (n : Aˣ) (h : A) - (h : A) ∈ W := by
  rw [lieSubmodule_contractionSubgroup hG q, Submodule.mem_inf]
  have hn := mem_contractionSubgroup.mp n.2
  have hLie := unitConjugation_mem_lieSubmodule hG (Subgroup.le_normalizer hn.1) h.2
  refine ⟨(lieSubmodule G hG).sub_mem hLie h.2, mem_contractionSpace.mpr ?_⟩
  let F (p : Aˣ) := unitConjugation p (h : A) - (h : A)
  have hF : Continuous F :=
    ((Units.continuous_val.mul continuous_const).mul
      (Units.continuous_val.comp continuous_inv)).sub continuous_const
  have hlim : Tendsto (fun m ↦ F (MulAut.conj (q ^ m)⁻¹ (n : Aˣ))) atTop (𝓝 (F 1)) :=
    hF.continuousAt.tendsto.comp hn.2
  have hF₀ : F 1 = 0 := by simp [F, unitConjugation_apply]
  rw [hF₀] at hlim
  have hEq (m : ℕ) : unitConjugation (q ^ m)⁻¹ (unitConjugation (n : Aˣ) (h : A) - h) =
      F (MulAut.conj (q ^ m)⁻¹ (n : Aˣ)) :=
    unitConjugation_displacement_conj (unitConjugation_inv_qpow_fixed hG h hh m)
  simpa only [hEq] using hlim

/-- In the exponential coordinates of the contraction subgroup, this is
the difference between the conjugate of the fixed element and that element. -/
def contractionSubgroupAdjointDisplacement (x : W) : W :=
  let n := contractionSubgroupExpHomeomorph hG hq x
  ⟨unitConjugation (n : Aˣ) (h : A) - h, unitConjugation_displacement_mem hG h hh n⟩

@[simp]
theorem coe_contractionSubgroupAdjointDisplacement_apply (x : W) :
    (contractionSubgroupAdjointDisplacement hG hq h hh x : A) =
      unitConjugation (contractionSubgroupExpHomeomorph hG hq x : Aˣ) (h : A) - h :=
  rfl

@[simp]
theorem contractionSubgroupAdjointDisplacement_zero :
    contractionSubgroupAdjointDisplacement hG hq h hh 0 = 0 := by
  apply Subtype.ext
  simp [unitConjugation_apply]

private theorem coe_contractionSubgroupAdjointDisplacement_exp (x : W) :
    (contractionSubgroupAdjointDisplacement hG hq h hh x : A) =
      exp (x : A) * (h : A) * exp (-(x : A)) - h := by
  rw [coe_contractionSubgroupAdjointDisplacement_apply, unitConjugation_apply,
    coe_contractionSubgroupExpHomeomorph_apply, coe_expUnit, coe_expUnit_inv]

theorem contDiff_contractionSubgroupAdjointDisplacement :
    ContDiff ℝ ∞ (contractionSubgroupAdjointDisplacement hG hq h hh) := by
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl W
  let P := ((W).projectionOnto Q hQ).toContinuousLinearMap
  let j := (W).subtypeL
  let F (x : W) := exp (j x) * (h : A) * exp (-j x) - h
  have hF : ContDiff ℝ ∞ F :=
    ((((contDiff_exp A).comp j.contDiff).mul contDiff_const).mul
      ((contDiff_exp A).comp j.contDiff.neg)).sub contDiff_const
  have heq : contractionSubgroupAdjointDisplacement hG hq h hh = P ∘ F := by
    funext x
    change _ = P (exp (x : A) * (h : A) * exp (-(x : A)) - h)
    rw [← coe_contractionSubgroupAdjointDisplacement_exp hG hq h hh]
    exact ((W).projectionOnto_apply_left hQ _).symm
  rw [heq]
  exact P.contDiff.comp hF

/-- The adjoint action of the normalizing element on the contraction Lie
submodule, obtained from the negative displacement differential at zero. -/
def contractionSubgroupRestrictedAdjoint : W →L[ℝ] W :=
  -fderiv ℝ (contractionSubgroupAdjointDisplacement hG hq h hh) 0

theorem coe_contractionSubgroupRestrictedAdjoint (x : W) :
    (contractionSubgroupRestrictedAdjoint hG hq h hh x : A) = (h : A) * x - (x : A) * h := by
  let F := contractionSubgroupAdjointDisplacement hG hq h hh
  let j := (W).subtypeL
  let U (v : W) := exp (j v) * (h : A) * exp (-j v) - h
  have hF := contDiff_contractionSubgroupAdjointDisplacement hG hq h hh
  have hEq : j ∘ F = U := funext (coe_contractionSubgroupAdjointDisplacement_exp hG hq h hh)
  have hder := (j.hasFDerivAt.comp 0 ((hF.differentiable (by simp) 0).hasFDerivAt)).fderiv
  rw [hEq] at hder
  have hexp : HasFDerivAt (exp : A → A) (1 : A →L[ℝ] A) (j 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero
  have hnexp : HasFDerivAt (exp : A → A) (1 : A →L[ℝ] A) ((-j) 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero
  have hd := (((hexp.comp 0 j.hasFDerivAt).mul_const' (h : A)).fun_mul'
    (hnexp.comp 0 (-j).hasFDerivAt)).sub_const (h : A)
  have hdx : fderiv ℝ U 0 x = (x : A) * (h : A) - (h : A) * x := by
    have he := DFunLike.congr_fun hd.fderiv x
    simpa only [U, j, add_apply, neg_apply, smul_apply, op_smul_eq_mul, smul_eq_mul, map_zero,
      Function.comp_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      exp_zero, neg_zero, one_apply_eq_self, one_mul, mul_one, mul_neg, sub_eq_add_neg, add_comm] using he
  have hr := DFunLike.congr_fun hder x
  change fderiv ℝ U 0 x = (fderiv ℝ F 0 x : A) at hr
  change -((fderiv ℝ F 0 x : W) : A) = _
  rw [← hr, hdx, neg_sub]

theorem isEquivariantUnderContractions_contractionSubgroupAdjointDisplacement :
    ∃ C : ℕ → W ≃L[ℝ] W, Langlands.Analysis.IsEquivariantUnderContractions atTop C C
      (contractionSubgroupAdjointDisplacement hG hq h hh) := by
  have hnorm (m : ℕ) : (q ^ m)⁻¹ ∈ Subgroup.normalizer (N : Set Aˣ) :=
    Subgroup.inv_mem _ (mem_normalizer_contractionSubgroup (G.pow_mem hq m)
      ((Commute.refl q).pow_right m))
  let C m := contractionLieConjugation hG (hnorm m)
  have hC (x : W) : Tendsto (fun m ↦ C m x) atTop (𝓝 0) := by
    apply Topology.IsInducing.tendsto_nhds_iff Topology.IsInducing.subtypeVal |>.mpr
    have hW : W ≤ contractionSpace q := by
      rw [lieSubmodule_contractionSubgroup hG q]
      exact inf_le_right
    exact mem_contractionSpace.mp (hW x.2)
  refine ⟨C, hC, hC, fun m x ↦ ?_⟩
  apply Subtype.ext
  rw [coe_contractionSubgroupAdjointDisplacement_apply,
    contractionExp_contractionLieConjugation hG hq (hnorm m)]
  change _ = unitConjugation (q ^ m)⁻¹
    (unitConjugation (contractionSubgroupExpHomeomorph hG hq x : Aˣ) (h : A) - h)
  exact (unitConjugation_displacement_conj (unitConjugation_inv_qpow_fixed hG h hh m)).symm

/-- When the restricted adjoint is invertible, displacement gives global
smooth coordinates for integration over the contraction subgroup. -/
theorem exists_homeomorph_contractionSubgroupAdjointDisplacement
    (hInv : IsUnit (contractionSubgroupRestrictedAdjoint hG hq h hh)) :
    ∃ e : W ≃ₜ W, ⇑e = contractionSubgroupAdjointDisplacement hG hq h hh ∧
      ContDiff ℝ ∞ e.symm := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ _
  obtain ⟨C, hC⟩ := isEquivariantUnderContractions_contractionSubgroupAdjointDisplacement hG hq h hh
  let J := ContinuousLinearEquiv.unitsEquiv ℝ W (-hInv.unit)
  have hJ : (J : W →L[ℝ] W) = fderiv ℝ (contractionSubgroupAdjointDisplacement hG hq h hh) 0 := by
    change -(hInv.unit : W →L[ℝ] W) = _
    rw [hInv.unit_spec, contractionSubgroupRestrictedAdjoint, neg_neg]
  have hF := contDiff_contractionSubgroupAdjointDisplacement hG hq h hh
  apply Langlands.Analysis.exists_homeomorph_of_equivariantUnderContractions hC hF
    (contractionSubgroupAdjointDisplacement_zero hG hq h hh) J
  rw [hJ]
  exact (hF.differentiable (by simp) 0).hasFDerivAt

/-- The displacement differential at any point has the determinant of
the negative restricted adjoint. -/
theorem det_fderiv_contractionSubgroupAdjointDisplacement (x : W) :
    (fderiv ℝ (contractionSubgroupAdjointDisplacement hG hq h hh) x).det =
      (-contractionSubgroupRestrictedAdjoint hG hq h hh).det := by
  let F := contractionSubgroupAdjointDisplacement hG hq h hh
  have hF := contDiff_contractionSubgroupAdjointDisplacement hG hq h hh
  obtain ⟨C, hC, _, hEq⟩ :=
    isEquivariantUnderContractions_contractionSubgroupAdjointDisplacement hG hq h hh
  have hdet (m : ℕ) : (fderiv ℝ F (C m x)).det = (fderiv ℝ F x).det := by
    let B : W →L[ℝ] W := C m
    have heq : F ∘ B = B ∘ F := funext (hEq m)
    have h₁ := ((hF.differentiable (by simp) (B x)).hasFDerivAt.comp x B.hasFDerivAt).fderiv
    have h₂ := (B.hasFDerivAt.comp x ((hF.differentiable (by simp) x).hasFDerivAt)).fderiv
    have hd := h₁.symm.trans ((congrArg (fun f ↦ fderiv ℝ f x) heq).trans h₂)
    have h := congrArg ContinuousLinearMap.det hd
    change LinearMap.det ((fderiv ℝ F (B x)).toLinearMap.comp B.toLinearMap) =
      LinearMap.det (B.toLinearMap.comp (fderiv ℝ F x).toLinearMap) at h
    rw [LinearMap.det_comp, LinearMap.det_comp] at h
    exact mul_right_cancel₀ (C m).toLinearEquiv.isUnit_det'.ne_zero (h.trans (mul_comm _ _))
  have hCont : Continuous (fun x ↦ (fderiv ℝ F x).det) :=
    ContinuousLinearMap.continuous_det.comp (hF.continuous_fderiv (by simp))
  have hlim : Tendsto (fun m ↦ (fderiv ℝ F (C m x)).det) atTop
      (𝓝 (fderiv ℝ F 0).det) := hCont.continuousAt.tendsto.comp (hC x)
  have h := tendsto_const_nhds_iff.mp
      (show Tendsto (fun _ : ℕ ↦ (fderiv ℝ F x).det) atTop (𝓝 (fderiv ℝ F 0).det) from
        by simpa only [hdet] using hlim)
  simpa only [contractionSubgroupRestrictedAdjoint, neg_neg] using h

/-- In the Haar normalization from the exponential chart, the contraction
subgroup orbital integral is the affine-subspace integral divided by the
absolute determinant of the restricted adjoint. -/
theorem integral_contractionSubgroup_adjoint
    [MeasurableSpace W] [BorelSpace W] [MeasurableSpace N] [BorelSpace N]
    (hInv : IsUnit (contractionSubgroupRestrictedAdjoint hG hq h hh))
    (μ : Measure W) [μ.IsAddHaarMeasure] (f : A → ℂ) :
    (∫ y : W, f ((h : A) + y) ∂μ) =
      |(contractionSubgroupRestrictedAdjoint hG hq h hh).det| •
        ∫ n : N, f (unitConjugation (n : Aˣ) (h : A))
          ∂μ.map (contractionSubgroupExpHomeomorph hG hq) := by
  let F := contractionSubgroupAdjointDisplacement hG hq h hh
  let D := contractionSubgroupRestrictedAdjoint hG hq h hh
  let e := contractionSubgroupExpHomeomorph hG hq
  obtain ⟨H, hH, _⟩ := exists_homeomorph_contractionSubgroupAdjointDisplacement hG hq h hh hInv
  have hF := contDiff_contractionSubgroupAdjointDisplacement hG hq h hh
  have hi : Function.Injective F := by simpa only [hH] using H.injective
  have hs : Function.Surjective F := by simpa only [hH] using H.surjective
  have hchange := integral_image_eq_integral_abs_det_fderiv_smul μ (s := univ)
    MeasurableSet.univ
    (fun x _ ↦ ((hF.differentiable (by simp) x).hasFDerivAt).hasFDerivWithinAt)
    hi.injOn (fun y : W ↦ f ((h : A) + y))
  rw [image_univ, hs.range_eq, setIntegral_univ, setIntegral_univ] at hchange
  have hdet (x : W) : |(fderiv ℝ F x).det| = |D.det| := by
    have he := det_fderiv_contractionSubgroupAdjointDisplacement hG hq h hh x
    change (fderiv ℝ F x).det = (-D).det at he
    rw [he, ← neg_one_smul ℝ D]
    change |LinearMap.det ((-1 : ℝ) • D.toLinearMap)| = |LinearMap.det D.toLinearMap|
    rw [LinearMap.det_smul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hval (x : W) : (h : A) + (F x : A) = unitConjugation (e x : Aˣ) (h : A) := by
    change (h : A) + (contractionSubgroupAdjointDisplacement hG hq h hh x : A) = _
    rw [coe_contractionSubgroupAdjointDisplacement_apply, ← add_sub_assoc,
      add_comm (h : A), add_sub_cancel_right]
  calc
    _ = ∫ x, |(fderiv ℝ F x).det| • f ((h : A) + (F x : A)) ∂μ := hchange
    _ = ∫ x, |D.det| • f (unitConjugation (e x : Aˣ) (h : A)) ∂μ := by
      apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      rw [hdet, hval]
    _ = _ := by
      rw [integral_smul]
      congr 1
      exact (e.toMeasurableEquiv.measurableEmbedding.integral_map (μ := μ)
        (fun n : N ↦ f (unitConjugation (n : Aˣ) (h : A)))).symm

end Langlands.RealReductive
