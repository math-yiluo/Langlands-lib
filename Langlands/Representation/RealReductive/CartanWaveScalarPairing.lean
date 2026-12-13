import Langlands.Representation.RealReductive.CartanWaveKernel
import Langlands.Representation.RealReductive.CasimirMultiplierScalarODE

/-!
# The scalar equation for a Cartan wave pairing

The wave paired against a smooth test probe obeys the weak wave equation.
An eigenfunction equation for the probe on the propagated support makes
this a scalar wave equation.
-/

noncomputable section

open Function Langlands.Analysis Langlands.Analysis.SumOfSquares Langlands.LinearLieGroup
  MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup.CasimirForm

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (B : R.CasimirForm)

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.Regular] [μ.IsMulRightInvariant]

local notation "D₀" => R.smoothTestFunctions
local notation "H" => Lp ℂ 2 μ
local notation "j" => R.smoothTestToL2 μ
local notation "S" => B.cartanTestResolvent μ
local notation "P" => B.shiftedCartanTestAction
local notation "X" => B.sumOfSquaresTestDerivative μ
local notation "hS" => resolvent_isPositive X
local notation "hd" => denseRange_resolvent X (R.denseRange_smoothTestToL2 μ)
local notation "W" => ResolventWave.wave hS

section OpenPositive

variable [μ.IsOpenPosMeasure]

/-- Pair the Cartan wave with a smooth test probe, linearly in the probe. -/
def cartanWavePairing (b : ℝ) (f q : D₀) (t : ℝ) : ℂ :=
  ⟪W b t (j f), j q⟫_ℂ

private def pairingVelocity (b : ℝ) (f q : D₀) (t : ℝ) : ℂ :=
  ⟪ResolventWave.velocity hS b t (j ((P ^ 2) f)), j q⟫_ℂ

private def innerLeftCLM (q : D₀) : H →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.comp ((innerSL ℂ (j q)).restrictScalars ℝ)

omit [μ.IsOpenPosMeasure] [μ.IsMulRightInvariant] in
private theorem innerLeftCLM_apply (q : D₀) (v : H) :
    innerLeftCLM μ q v = ⟪v, j q⟫_ℂ := by
  change (starRingEnd ℂ) ⟪j q, v⟫_ℂ = _
  exact inner_conj_symm _ _

private theorem hasDerivAt_cartanWavePairing (b : ℝ) (f q : D₀) (t : ℝ) :
    HasDerivAt (B.cartanWavePairing μ b f q) (B.pairingVelocity μ b f q t) t := by
  have h := ResolventWave.hasDerivAt_wave_apply_sq hS hd b t (j ((P ^ 2) f))
  rw [show (resolvent X ^ 2) (j ((P ^ 2) f)) = j f from
    B.cartanTestResolvent_pow_apply_shiftedCartanTestAction_pow μ 2 f] at h
  unfold cartanWavePairing pairingVelocity
  simpa only [Function.comp_def, innerLeftCLM_apply μ] using
    (innerLeftCLM μ q).hasFDerivAt.comp_hasDerivAt t h

private theorem inner_acceleration (b : ℝ) (f q : D₀) (t : ℝ) :
    ⟪ResolventWave.acceleration hS b t (j ((P ^ 2) f)), j q⟫_ℂ =
      B.cartanWavePairing μ b f ((b : ℂ) • q - P q) t := by
  let v := j ((P ^ 2) f)
  let w := W b t (j f)
  let d := ResolventWave.acceleration hS b t v
  have hq : S (j (P q)) = j q := B.cartanTestResolvent_apply_sub_sumOfSquaresTestAction μ q
  have hw : ResolventWave.displacement hS b t v = w := by
    rw [← ResolventWave.wave_apply_sq hS hd]
    exact congrArg (W b t)
      (B.cartanTestResolvent_pow_apply_shiftedCartanTestAction_pow μ 2 f)
  have hSadj (x y : H) : ⟪S x, y⟫_ℂ = ⟪x, S y⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left]
    change _ = ⟪star S x, y⟫_ℂ
    rw [show star S = S from (hS).isSelfAdjoint.star_eq]
  have hD : S d = (b • S - 1) w := by
    rw [← hw]
    exact DFunLike.congr_fun (ResolventWave.resolvent_mul_acceleration hS b t) v
  change ⟪d, j q⟫_ℂ = ⟪w, j ((b : ℂ) • q - P q)⟫_ℂ
  rw [← hq, ← hSadj, hD, sub_apply, one_apply_eq_self,
    smul_apply, ← algebraMap_smul ℂ b, inner_sub_left, inner_smul_left, hSadj, hq,
    map_sub j, map_smul j, inner_sub_right, inner_smul_right]
  simp

private theorem hasDerivAt_pairingVelocity (b : ℝ) (f q : D₀) (t : ℝ) :
    HasDerivAt (B.pairingVelocity μ b f q) (B.cartanWavePairing μ b f ((b : ℂ) • q - P q) t) t := by
  rw [← B.inner_acceleration μ b f q t]
  unfold pairingVelocity
  simpa only [Function.comp_def, innerLeftCLM_apply μ] using
    (innerLeftCLM μ q).hasFDerivAt.comp_hasDerivAt t
      (ResolventWave.hasDerivAt_velocity_apply hS b t (j ((P ^ 2) f)))

theorem cartanWavePairing_eq_mul_of_eqOn_cartanTube (b : ℝ) {r : ℝ} (hr : 0 ≤ r)
    {f : D₀} (hf : tsupport (f : G → ℂ) ⊆ R.cartanTube B r) (p q : D₀) (z : ℂ) (t : ℝ)
    (h : EqOn (p : G → ℂ) ((z • q : D₀) : G → ℂ)
      (R.cartanTube B (r + |t|))) :
    B.cartanWavePairing μ b f p t = z * B.cartanWavePairing μ b f q t := by
  let v := W b t (j f)
  have hv : v ∈ B.cartanTubeL2 μ (r + |t|) :=
    B.wave_smoothTestToL2_mem_cartanTubeL2 μ hr f hf b t
  have hzero := (B.mem_cartanTubeL2_iff μ (add_nonneg hr (abs_nonneg t))).mp hv
  change ⟪v, j p⟫_ℂ = z * ⟪v, j q⟫_ℂ
  rw [← inner_smul_right, ← map_smul j, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hzero, R.smoothTestToL2_ae_eq μ p, R.smoothTestToL2_ae_eq μ (z • q)] with g hgz hD hq
  rw [hD, hq]
  by_cases hmem : g ∈ R.cartanTube B (r + |t|)
  · rw [h hmem]
  · rw [hgz hmem, inner_zero_left, inner_zero_left]

theorem cartanWavePairing_eq_scalarWave_of_weakEquation (b : ℝ) {T : ℝ} (hT : 0 < T)
    (f q : D₀) (z : ℂ)
    (hq : ∀ t ∈ Ioo (-T) T,
      B.cartanWavePairing μ b f ((b : ℂ) • q - P q) t = z * B.cartanWavePairing μ b f q t) :
    EqOn (B.cartanWavePairing μ b f q) (fun t => ⟪j f, j q⟫_ℂ * CasimirMultiplier.scalarWave z t)
      (Ioo (-T) T) := by
  have h₀ : B.cartanWavePairing μ b f q 0 = ⟪j f, j q⟫_ℂ := by
    rw [cartanWavePairing, ResolventWave.wave_zero hS hd, one_apply_eq_self]
  rw [← h₀]
  apply CasimirMultiplier.eqOn_mul_scalarWave_of_hasDerivAt hT z
    (fun t _ => B.hasDerivAt_cartanWavePairing μ b f q t)
  · intro t ht
    rw [← hq t ht]
    exact B.hasDerivAt_pairingVelocity μ b f q t
  · rw [pairingVelocity, ResolventWave.velocity_zero hS, zero_apply,
      inner_zero_left]

end OpenPositive

variable [μ.IsHaarMeasure]

theorem inner_cartanTestWaveAverage_eq_transform_mul_of_weakEquation (b : ℝ)
    (α : CasimirMultiplier) (f q : D₀) (z : ℂ)
    (hq : ∀ t ∈ Ioo (-(α.radius + 1)) (α.radius + 1),
      B.cartanWavePairing μ b f ((b : ℂ) • q - P q) t = z * B.cartanWavePairing μ b f q t) :
    ⟪j f, B.cartanTestWaveAverage μ b α.profile α.contDiff_profile.continuous
      α.hasCompactSupport_profile (j q)⟫_ℂ = α.transform z * ⟪j f, j q⟫_ℂ := by
  let a := ResolventWave.conjProfile α.profile
  have ha := ResolventWave.continuous_conjProfile α.contDiff_profile.continuous
  have hac := ResolventWave.hasCompactSupport_conjProfile α.hasCompactSupport_profile
  let u (t : ℝ) := a t • W b t (j f)
  have hu : Integrable u := (ha.smul (ResolventWave.continuous_wave_apply hS hd b (j f)))
    |>.integrable_of_hasCompactSupport hac.smul_right
  rw [← ContinuousLinearMap.adjoint_inner_left,
    B.adjoint_cartanTestWaveAverage μ b α.contDiff_profile.continuous α.hasCompactSupport_profile]
  change ⟪∫ t : ℝ, u t, j q⟫_ℂ = _
  have hpair : ⟪∫ t : ℝ, u t, j q⟫_ℂ =
      ∫ t : ℝ, α.profile t * B.cartanWavePairing μ b f q t := by
    rw [← inner_conj_symm (∫ t : ℝ, u t) (j q), ← integral_inner hu (j q), ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [u, cartanWavePairing, a, ResolventWave.conjProfile]
    rw [inner_smul_right, map_mul, inner_conj_symm]
    simp
  rw [hpair, α.transform_eq_integral_scalarWave z, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  by_cases h : α.profile t = 0
  · simp [h]
  · have ht := α.support_profile_subset h
    have ht' : t ∈ Ioo (-(α.radius + 1)) (α.radius + 1) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hT : 0 < α.radius + 1 := by linarith [α.radius_nonneg]
    rw [B.cartanWavePairing_eq_scalarWave_of_weakEquation μ b hT f q z hq ht']
    ring

/-- The averaged wave pairs with a local eigenfunction by the scalar
Casimir transform. The probe equation is only needed on a tube containing
the supports propagated during the time profile. -/
theorem inner_cartanTestWaveAverage_eq_transform_mul_of_local_eigen (b : ℝ)
    (α : CasimirMultiplier) {r : ℝ} (hr : 0 ≤ r)
    {f : D₀} (hf : tsupport (f : G → ℂ) ⊆ R.cartanTube B r) (q : D₀) (z : ℂ)
    (hq : EqOn (((b : ℂ) • q - P q : D₀) : G → ℂ) ((z • q : D₀) : G → ℂ)
      (R.cartanTube B (r + (α.radius + 1)))) :
    ⟪j f, B.cartanTestWaveAverage μ b α.profile α.contDiff_profile.continuous
      α.hasCompactSupport_profile (j q)⟫_ℂ = α.transform z * ⟪j f, j q⟫_ℂ := by
  apply B.inner_cartanTestWaveAverage_eq_transform_mul_of_weakEquation μ b α f q z
  intro t ht
  have ht' : |t| ≤ α.radius + 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
  have hsub : R.cartanTube B (r + |t|) ⊆ R.cartanTube B (r + (α.radius + 1)) :=
    fun g hg => (B.mem_cartanTube_iff_cartanRadius_le g (by linarith [α.radius_nonneg])).mpr
      (((B.mem_cartanTube_iff_cartanRadius_le g (add_nonneg hr (abs_nonneg t))).mp hg).trans
        (add_le_add_right ht' _))
  exact B.cartanWavePairing_eq_mul_of_eqOn_cartanTube μ b hr hf _ q z t (hq.mono hsub)

end Langlands.RealReductive.RealReductiveGroup.CasimirForm
