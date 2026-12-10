import Langlands.Representation.RealReductive.IwasawaDecompositionProof
import Langlands.Representation.RealReductive.ProductExpChart
import Langlands.Representation.RealReductive.SphericalXiLogComparison

/-! # The differential of the Iwasawa log weight -/

noncomputable section

open Filter Function Langlands.LinearLieGroup Langlands.Shimura Set
open scoped ContDiff Manifold Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates

universe u v

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (d : R.IwasawaCoordinates)

theorem contDiff_rho_projection_exp :
    ContDiff ℝ ∞ (fun Y : R.lieAlgebra => d.rho (d.projection (R.exp Y))) := by
  let := R.expChartedSpace
  let := R.compactChartedSpace
  let := R.rangeChartedSpace
  obtain ⟨Ψ, hΨ⟩ :=
    (iwasawaDecomposition A G R d.split d.isMaximalAbelian d.direction d.isRegular).2
  have hhome : Ψ.toHomeomorph = d.homeomorph :=
    Homeomorph.ext (congrFun (hΨ.trans d.homeomorph_eq_iwasawaMap.symm))
  have hp : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, d.split) ∞ d.projection := by
    have h := contMDiff_fst.comp Ψ.symm.contMDiff
    change ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, d.split) ∞
      (fun g => (Ψ.toHomeomorph.symm g).1) at h
    change ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, d.split) ∞
      (fun g => (d.homeomorph.symm g).1)
    rwa [← hhome]
  have he : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) ∞ R.exp :=
    (R.contMDiff_rangeEquiv_and_symm ∞).2.comp R.isExpLieAlgebra.contMDiff_expG
  exact (d.rho.toContinuousLinearMap.contDiff.contMDiff.comp (hp.comp he)).contDiff

/-- The differential at zero of the Iwasawa log weight in exponential coordinates. -/
def iwasawaLogDerivative : R.lieAlgebra →L[ℝ] ℝ :=
  fderiv ℝ (fun Y : R.lieAlgebra => d.rho (d.projection (R.exp Y))) 0

theorem hasFDerivAt_rho_projection_exp :
    HasFDerivAt (fun Y : R.lieAlgebra => d.rho (d.projection (R.exp Y)))
      d.iwasawaLogDerivative 0 :=
  (d.contDiff_rho_projection_exp.differentiable (by simp)).differentiableAt.hasFDerivAt

private theorem hasDerivAt_rho_projection_exp_smul_zero (Y : R.lieAlgebra) :
    HasDerivAt (fun t : ℝ => d.rho (d.projection (R.exp (t • Y))))
      (d.iwasawaLogDerivative Y) 0 := by
  have hline : HasDerivAt (fun t : ℝ => t • Y) Y 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const Y
  exact d.hasFDerivAt_rho_projection_exp.comp_hasDerivAt_of_eq 0 hline (by simp)

theorem iwasawaLogDerivative_split (X : d.split) :
    d.iwasawaLogDerivative (X : R.lieAlgebra) = d.rho X := by
  have hval (t : ℝ) : d.projection (R.exp (t • (X : R.lieAlgebra))) = t • X := by
    simpa only [SetLike.val_smul, ZeroMemClass.coe_zero, R.exp_zero, Subgroup.coe_one, mul_one] using
      d.projection_factors (t • X) 0 1
  have h := d.hasDerivAt_rho_projection_exp_smul_zero (X : R.lieAlgebra)
  simp_rw [hval, map_smul, smul_eq_mul] at h
  exact h.unique (by
    simpa only [id_eq, one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const (d.rho X))

theorem iwasawaLogDerivative_nilpotent
    (Y : R.iwasawaNilpotentSpace (d.direction : R.lieAlgebra)) :
    d.iwasawaLogDerivative (Y : R.lieAlgebra) = 0 := by
  have hval (t : ℝ) : d.projection (R.exp (t • (Y : R.lieAlgebra))) = 0 := by
    simpa only [SetLike.val_smul, ZeroMemClass.coe_zero, R.exp_zero, Subgroup.coe_one, one_mul,
      mul_one] using
      d.projection_factors 0 (t • Y) 1
  have h := d.hasDerivAt_rho_projection_exp_smul_zero (Y : R.lieAlgebra)
  simp_rw [hval, map_zero] at h
  exact h.unique (hasDerivAt_const _ _)

theorem iwasawaLogDerivative_compact {Y : R.lieAlgebra} (hY : Y ∈ R.realKAlgebra) :
    d.iwasawaLogDerivative Y = 0 := by
  have hval (t : ℝ) : d.projection (R.exp (t • Y)) = 0 :=
    d.projection_coe_compact ⟨_, R.exp_mem_maximalCompact (R.realKAlgebra.smul_mem t hY)⟩
  have h := d.hasDerivAt_rho_projection_exp_smul_zero Y
  simp_rw [hval, map_zero] at h
  exact h.unique (hasDerivAt_const _ _)

theorem projection_compact_mul_exp (k : R.maximalCompact) (Y : R.lieAlgebra) :
    d.projection ((k : G) * R.exp Y) = d.projection (R.exp (R.adjoint (k : G) Y)) := by
  simpa only [R.exp_adjoint_eq, Subgroup.coe_inv] using
    (d.projection_mul_compact ((k : G) * R.exp Y) k⁻¹).symm

theorem exp_split_add (X Z : d.split) :
    R.exp ((X + Z : d.split) : R.lieAlgebra) =
      R.exp (X : R.lieAlgebra) * R.exp (Z : R.lieAlgebra) :=
  R.exp_add_of_commute (sub_eq_zero.mp
    (congrArg (fun W : d.split => ((W : R.lieAlgebra) : A))
      (d.isMaximalAbelian.prop.2.trivial X Z)))

theorem hasDerivAt_rho_projection_mul_exp (g : G) (Z : d.split) (t : ℝ)
    {B : d.split} {Y : R.iwasawaNilpotentSpace (d.direction : R.lieAlgebra)}
    {k : R.maximalCompact}
    (h : g * R.exp (t • (Z : R.lieAlgebra)) =
      R.exp (B : R.lieAlgebra) * R.exp (Y : R.lieAlgebra) * (k : G)) :
    HasDerivAt (fun s : ℝ => d.rho (d.projection (g * R.exp (s • (Z : R.lieAlgebra)))))
      (d.iwasawaLogDerivative (R.adjoint (k : G) (Z : R.lieAlgebra))) t := by
  have hval (s : ℝ) : d.projection (g * R.exp (s • (Z : R.lieAlgebra))) =
      B + d.projection (R.exp ((s - t) • R.adjoint (k : G) (Z : R.lieAlgebra))) := by
    have hs : s • Z = t • Z + (s - t) • Z := by
      rw [← add_smul]
      congr 1
      ring
    change d.projection (g * R.exp ((s • Z : d.split) : R.lieAlgebra)) = _
    rw [hs, d.exp_split_add, ← mul_assoc, SetLike.val_smul, h]
    simp only [mul_assoc, d.projection_exp_split_mul, d.projection_exp_nilpotent_mul,
      d.projection_compact_mul_exp, SetLike.val_smul, map_smul]
  have hline : HasDerivAt (fun s : ℝ => (s - t) • R.adjoint (k : G) (Z : R.lieAlgebra))
      (R.adjoint (k : G) (Z : R.lieAlgebra)) t := by
    simpa only [id_eq, one_smul] using (((hasDerivAt_id t).sub_const t).smul_const
      (R.adjoint (k : G) (Z : R.lieAlgebra)))
  have hfd := d.hasFDerivAt_rho_projection_exp.comp_hasDerivAt_of_eq t hline (by simp)
  have hfd' := hfd.const_add (d.rho B)
  rwa [show (fun s : ℝ => d.rho (d.projection (g * R.exp (s • (Z : R.lieAlgebra))))) =
    (fun s : ℝ => d.rho B + d.rho (d.projection
      (R.exp ((s - t) • R.adjoint (k : G) (Z : R.lieAlgebra))))) by simp_rw [hval, map_add]]

theorem exists_iwasawaLogModulus_exp_bound :
    ∃ B ε : ℝ, 0 < B ∧ 0 < ε ∧
      ∀ Y : R.lieAlgebra, ‖Y‖ < ε → d.iwasawaLogModulus (R.exp Y) ≤ B * ‖Y‖ := by
  let f (Y : R.lieAlgebra) := d.rho (d.projection (R.exp Y))
  have hf₀ : f 0 = 0 := by
    simpa only [f, R.exp_zero, Subgroup.coe_one, map_zero] using
      congrArg d.rho (d.projection_coe_compact 1)
  have hsmall : ∀ᶠ Y : R.lieAlgebra in 𝓝 0,
      |f Y - d.iwasawaLogDerivative Y| ≤ ‖Y‖ := by
    have h := d.hasFDerivAt_rho_projection_exp.isLittleO.bound (c := (1 : ℝ)) zero_lt_one
    simpa only [f, hf₀, sub_zero, one_mul, Real.norm_eq_abs] using h
  obtain ⟨ε, hε, hsmall⟩ := Metric.eventually_nhds_iff.mp hsmall
  have hlocal (Y : R.lieAlgebra) (hY : ‖Y‖ < ε) :
      |f Y| ≤ (1 + ‖d.iwasawaLogDerivative‖) * ‖Y‖ := by
    have h := hsmall (by simpa only [dist_zero_right] using hY)
    calc
      |f Y| = |(f Y - d.iwasawaLogDerivative Y) + d.iwasawaLogDerivative Y| := by
        rw [sub_add_cancel]
      _ ≤ |f Y - d.iwasawaLogDerivative Y| + |d.iwasawaLogDerivative Y| := abs_add_le _ _
      _ ≤ (1 + ‖d.iwasawaLogDerivative‖) * ‖Y‖ := by
        rw [add_mul, one_mul]
        exact add_le_add h (by simpa only [Real.norm_eq_abs] using d.iwasawaLogDerivative.le_opNorm Y)
  let := R.compactSpace_maximalCompact
  have hu : Continuous (fun k : R.maximalCompact => ‖(R.toUnits (k : G) : A)‖) :=
    (Units.continuous_val.comp (R.isEmbedding.continuous.comp continuous_subtype_val)).norm
  obtain ⟨M, hM⟩ := (isCompact_range hu).bddAbove
  let C := (max M 1) ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hadj (k : R.maximalCompact) (Y : R.lieAlgebra) :
      ‖R.adjoint (k : G) Y‖ ≤ C * ‖Y‖ := by
    change ‖(R.adjoint (k : G) Y : A)‖ ≤ _
    rw [R.coe_adjoint_apply]
    have hk : ‖(R.toUnits (k : G) : A)‖ ≤ max M 1 := (hM ⟨k, rfl⟩).trans (le_max_left _ _)
    have hki : ‖((R.toUnits (k : G))⁻¹ : Aˣ).val‖ ≤ max M 1 := by
      rw [← map_inv]
      exact (hM ⟨k⁻¹, rfl⟩).trans (le_max_left _ _)
    calc
      _ ≤ (‖(R.toUnits (k : G) : A)‖ * ‖(Y : A)‖) *
          ‖((R.toUnits (k : G))⁻¹ : Aˣ).val‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (max M 1 * ‖Y‖) * max M 1 := by
        have hnorm : ‖(Y : A)‖ = ‖Y‖ := rfl
        rw [hnorm]
        gcongr
      _ = C * ‖Y‖ := by unfold C; ring
  refine ⟨(1 + ‖d.iwasawaLogDerivative‖) * C, ε / C, by positivity, by positivity, ?_⟩
  intro Y hY
  rw [iwasawaLogModulus]
  apply ciSup_le
  intro k
  rw [d.projection_compact_mul_exp]
  have hY' : ‖R.adjoint (k : G) Y‖ < ε :=
    (hadj k Y).trans_lt (by linarith [(lt_div_iff₀ hC).mp hY])
  exact (hlocal _ hY').trans (by rw [mul_assoc]; gcongr; exact hadj k Y)

end Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates
