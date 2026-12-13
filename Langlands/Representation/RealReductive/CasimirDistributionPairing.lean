import Langlands.Representation.RealReductive.CasimirMultiplierTestRepresentation
import Langlands.Representation.RealReductive.RightDistributionConvolution
import Langlands.Geometry.Manifold.LieGroupIntegrationByParts

/-! # Local Casimir pairing for compact eigencomponents of distributions -/

noncomputable section

open Filter Function Langlands.LinearLieGroup MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Pointwise Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "D₀" => R.smoothTestFunctions
local notation "T" => Module.End ℂ D₀

namespace CasimirForm

variable (B : R.CasimirForm) [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [μ.IsHaarMeasure] [μ.Regular] [μ.IsMulRightInvariant] [μ.IsInvInvariant]

local notation "j" => R.smoothTestToL2 μ
local notation "C" => B.compactCasimirTestAction

/-- Conjugate of the right convolution. In the first slot of the complex
inner product this implements the bilinear distribution pairing. -/
def distributionDualTest (a : R.kFiniteDistributionAlgebra) (p : D₀) : D₀ := by
  have ha := IsIntegralExchange.of_mem_kFiniteDistributionAlgebra (μ := μ) a.property
  let w := ha.rightTestAction p
  exact ⟨fun g => star ((w : G → ℂ) g), Complex.conjCLE.contDiff.contMDiff.comp w.2.1,
    w.2.2.mono' fun g hg => subset_tsupport _ (by simpa [mem_support] using hg)⟩

omit [μ.Regular] [μ.IsInvInvariant] in
theorem inner_distributionDualTest (a : R.kFiniteDistributionAlgebra) (p f : D₀) :
    ⟪j (distributionDualTest μ a p), j f⟫_ℂ =
      ∫ x, (p : G → ℂ) x * ((a : T) f : G → ℂ) x ∂μ := by
  have ha := IsIntegralExchange.of_mem_kFiniteDistributionAlgebra (μ := μ) a.property
  rw [R.inner_smoothTestToL2, ← ha.integral_rightTestAction_mul
    (R.kFiniteDistribution_commute_leftTranslateSmoothTest a)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change (f : G → ℂ) x * star (star ((ha.rightTestAction p : G → ℂ) x)) = _
    rw [star_star, mul_comm]

omit [μ.IsInvInvariant] in
theorem compactCasimirTestAction_distributionDualTest (a : R.kFiniteDistributionAlgebra)
    {lam : ℝ} (ha : (a : T) * C = (lam : ℂ) • (a : T)) (p : D₀) :
    C (distributionDualTest μ a p) = (lam : ℂ) • distributionDualTest μ a p := by
  let u := distributionDualTest μ a p
  have h (f : D₀) : ⟪j (C u), j f⟫_ℂ = ⟪j ((lam : ℂ) • u), j f⟫_ℂ := by
    have he := DFunLike.congr_fun ha f
    change (a : T) (C f) = (lam : ℂ) • (a : T) f at he
    rw [B.inner_compactCasimirTestAction, map_smul, inner_smul_left, Complex.conj_ofReal,
      inner_distributionDualTest, inner_distributionDualTest, he, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_left_comm _ _ _)
  apply R.smoothTestToL2_injective μ
  apply sub_eq_zero.mp
  rw [← inner_self_eq_zero (𝕜 := ℂ),
    inner_sub_left]
  exact sub_eq_zero.mpr (by rw [← map_sub]; exact h _)

omit [μ.Regular] [μ.IsInvInvariant] [μ.IsMulRightInvariant] in
theorem tsupport_distributionDualTest (a : R.kFiniteDistributionAlgebra) {p : D₀}
    {r : ℝ} (hr : 0 ≤ r) (hp : tsupport (p : G → ℂ) ⊆ R.cartanTube B r) :
    tsupport (distributionDualTest μ a p : G → ℂ) ⊆ R.cartanTube B r := by
  have ha := IsIntegralExchange.of_mem_kFiniteDistributionAlgebra (μ := μ) a.property
  have he : tsupport (distributionDualTest μ a p : G → ℂ) ⊆ tsupport (R.rightConvolution p a) := by
    apply closure_mono
    intro x hx
    change star (R.rightConvolution p a x) ≠ 0 at hx
    simpa [mem_support] using hx
  intro x hx
  obtain ⟨g, hg, k, hk, rfl⟩ := ha.tsupport_rightConvolution_subset p (he hx)
  rw [B.mem_cartanTube_iff_cartanRadius_le _ hr, cartanRadius,
    B.cartanRadiusSq_mul_compact g ⟨k, hk⟩]
  exact (B.mem_cartanTube_iff_cartanRadius_le g hr).mp (hp hg)

omit [μ.Regular] [μ.IsInvInvariant] [μ.IsMulRightInvariant] in
private theorem test_zero_at_one_of_integral_zero (u : D₀)
    (h : ∀ p : D₀, tsupport (p : G → ℂ) ⊆ R.cartanTube B 1 →
      (∫ x, (p : G → ℂ) x * (u : G → ℂ) x ∂μ) = 0) : (u : G → ℂ) 1 = 0 := by
  have := R.t2Space
  have := R.secondCountableTopology
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace R.lieAlgebra G
  have h0 : (1 : G) ∈ R.cartanTube B 0 :=
    ⟨1, R.maximalCompact.one_mem, 0, R.pSpace.zero_mem, by simp, by simp [R.exp_zero]⟩
  have hi : (1 : G) ∈ interior (R.cartanTube B 1) := by
    have hrad := (B.mem_cartanTube_iff_cartanRadius_le (1 : G) le_rfl).mp h0
    refine mem_interior_iff_mem_nhds.mpr (mem_of_superset
      ((isOpen_lt B.continuous_cartanRadius continuous_const).mem_nhds
        (hrad.trans_lt zero_lt_one)) ?_)
    exact fun g hg => (B.mem_cartanTube_iff_cartanRadius_le g zero_le_one).mpr hg.le
  obtain ⟨χ, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤)
    isClosed_singleton (singleton_subset_iff.mpr hi)
  have hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => (χ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp χ.contMDiff
  have hz : (fun x => (χ x : ℂ) * (u : G → ℂ) x) = 0 := by
    apply Langlands.Geometry.Manifold.eq_zero_of_forall_integral_mul_eq_zero
      (E := R.lieAlgebra) μ (hχ.continuous.mul u.2.1.continuous)
    intro ψ hψ _
    have hs : tsupport (fun x => (χ x : ℂ) * ψ x) ⊆ R.cartanTube B 1 := by
      apply closure_minimal _ (B.isCompact_cartanTube 1).isClosed
      intro x hx
      by_contra hn
      exact hx (by simp [h0 x hn])
    let : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := ⟨by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (contDiff_fst.mul contDiff_snd).contMDiff⟩
    let p : D₀ := ⟨_, hχ.mul hψ,
      (B.isCompact_cartanTube 1).of_isClosed_subset (isClosed_tsupport _) hs⟩
    exact (integral_congr_ae (Eventually.of_forall fun x => mul_right_comm _ _ _)).trans (h p hs)
  obtain ⟨U, -, hU, hχU⟩ := mem_nhdsSet_iff_exists.mp h1
  have hχ1 : χ 1 = 1 := hχU (hU (mem_singleton _))
  simpa [hχ1] using congrFun hz 1

variable {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra} {s : Fin N → ℝ}

theorem distribution_at_one_wave_of_local_casimir (hY : B.IsAdaptedBasis Y s)
    (α : CasimirMultiplier) (a : R.kFiniteDistributionAlgebra)
    {lam : ℝ} (ha : (a : T) * C = (lam : ℂ) • (a : T))
    (q : D₀) (z : ℂ)
    (hq : EqOn (R.envelopingTestAction (R.casimir Y s) q : G → ℂ)
      ((z • q : D₀) : G → ℂ) (R.cartanTube B (1 + (α.radius + 1)))) :
    ((a : T) (B.casimirWaveAverageOnTests μ lam α q) : G → ℂ) 1 =
      α.transform z * ((a : T) q : G → ℂ) 1 := by
  let w := B.casimirWaveAverageOnTests μ lam α q
  apply sub_eq_zero.mp
  apply B.test_zero_at_one_of_integral_zero μ ((a : T) w - α.transform z • (a : T) q)
  intro p hp
  rw [← map_smul, ← map_sub, ← inner_distributionDualTest μ a p, map_sub, map_smul,
    inner_sub_right, inner_smul_right, sub_eq_zero]
  unfold w casimirWaveAverageOnTests
  rw [smoothTestToL2_cartanTestWaveAverageOnTests μ B]
  exact B.inner_cartanTestWaveAverage_eq_transform_mul_of_local_casimir μ hY α zero_le_one
    (B.tsupport_distributionDualTest μ a zero_le_one hp)
    (B.compactCasimirTestAction_distributionDualTest μ a ha p) q z hq

end CasimirForm
end Langlands.RealReductive.RealReductiveGroup
