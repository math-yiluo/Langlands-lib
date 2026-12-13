import Langlands.Representation.RealReductive.CompactDistributionOrbit
import Langlands.Representation.RealReductive.CasimirDistributionPairing

/-! # Right compact derivatives in a finite distribution orbit -/

noncomputable section

open Filter Function Langlands.LinearLieGroup MeasureTheory Set
open scoped InnerProductSpace Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace

local notation "D₀" => R.smoothTestFunctions
local notation "T" => Module.End ℂ R.smoothTestFunctions
local notation "τ" => R.rightTranslateTest

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
  [μ.IsMulRightInvariant]

local notation "j" => R.smoothTestToL2 μ

/-- Weak matrix entries of an endomorphism using pairs of smooth tests. -/
def operatorTestPairing : T →ₗ[ℂ] (D₀ → D₀ → ℂ) where
  toFun a p f := ⟪j p, j (a f)⟫_ℂ
  map_add' a b := by
    funext p f
    simp only [LinearMap.add_apply, map_add, inner_add_right, Pi.add_apply]
  map_smul' c a := by
    funext p f
    simp only [LinearMap.smul_apply, map_smul, inner_smul_right, Pi.smul_apply,
      RingHom.id_apply, smul_eq_mul]

omit [μ.Regular] [μ.IsMulRightInvariant] in
theorem operatorTestPairing_injective : Injective (R.operatorTestPairing μ) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro a ha
  refine LinearMap.ext fun f => R.smoothTestToL2_injective μ ?_
  rw [LinearMap.zero_apply, map_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
  exact congrFun (congrFun ha (a f)) f

omit [μ.Regular] [μ.IsMulRightInvariant] in
/-- Pointwise complex conjugation on smooth tests. -/
def conjugateSmoothTest (p : D₀) : D₀ :=
  ⟨fun g => star ((p : G → ℂ) g), Complex.conjCLE.contDiff.contMDiff.comp p.2.1,
    p.2.2.mono' fun g hg => subset_tsupport _ (by simpa [mem_support] using hg)⟩

omit [μ.Regular] in
theorem operatorTestPairing_eq_dual (a : R.kFiniteDistributionAlgebra) (p f : D₀) :
    R.operatorTestPairing μ a p f =
      ⟪j (CasimirForm.distributionDualTest μ a (R.conjugateSmoothTest p)), j f⟫_ℂ := by
  change ⟪j p, j ((a : T) f)⟫_ℂ = _
  rw [R.inner_smoothTestToL2, CasimirForm.inner_distributionDualTest]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)

include μ in
theorem mul_invariantTestDerivative_mem_rightOperatorOrbitSpan (a : R.kFiniteDistributionAlgebra)
    {b : T} (hb : b ∈ R.rightOperatorOrbitSpan a) (Y : R.realKAlgebra) :
    b * R.invariantTestDerivative Y ∈ R.rightOperatorOrbitSpan a := by
  let W := R.rightOperatorOrbitSpan a
  let L := R.operatorTestPairing μ
  let : FiniteDimensional ℂ (W.map L) := Module.Finite.iff_fg.mpr
    ((R.hasFiniteOperatorOrbits_of_mem a.2).right.map L)
  have hclosed : IsClosed (W.map L : Set (D₀ → D₀ → ℂ)) :=
    Submodule.closed_of_finiteDimensional _
  let γ (t : ℝ) : R.maximalCompact := ⟨R.exp (t • (Y : R.lieAlgebra)),
    R.exp_mem_maximalCompact (R.realKAlgebra.smul_mem t Y.2)⟩
  let F (t : ℝ) := L (b * τ (γ t))
  have hF (t : ℝ) : F t ∈ W.map L :=
    ⟨_, R.mul_mem_rightOperatorOrbitSpan hb (γ t), rfl⟩
  have hlim : Tendsto (slope F 0) (𝓝[≠] (0 : ℝ)) (𝓝 (L (b * R.invariantTestDerivative Y))) := by
    refine tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun f => ?_
    let b' : R.kFiniteDistributionAlgebra := ⟨b, R.mem_distribution_of_mem_rightOperatorOrbitSpan a.2 hb⟩
    have hd := R.hasDerivAt_inner_compactExpTranslate μ Y
      (j (CasimirForm.distributionDualTest μ b' (R.conjugateSmoothTest p))) f
    simp_rw [← R.operatorTestPairing_eq_dual] at hd
    exact hd.tendsto_slope
  have hmem : L (b * R.invariantTestDerivative Y) ∈ W.map L := by
    refine hclosed.mem_of_tendsto hlim (Eventually.of_forall fun t => ?_)
    change (t - 0)⁻¹ • (F t - F 0) ∈ W.map L
    rw [← Complex.coe_smul]
    exact (W.map L).smul_mem _ ((W.map L).sub_mem (hF t) (hF 0))
  obtain ⟨c, hc, he⟩ := hmem
  exact R.operatorTestPairing_injective μ he ▸ hc

namespace CasimirForm

variable {R} (B : R.CasimirForm)

include μ in
theorem mul_compactCasimirTestAction_mem_rightOperatorOrbitSpan
    (a : R.kFiniteDistributionAlgebra) {b : T} (hb : b ∈ R.rightOperatorOrbitSpan a) :
    b * B.compactCasimirTestAction ∈ R.rightOperatorOrbitSpan a := by
  have he : B.compactCasimirTestAction = ∑ i, R.invariantTestDerivative (B.compactBasis i) *
      R.invariantTestDerivative (B.compactBasis i) := by
    refine LinearMap.ext fun f => ?_
    rw [B.compactCasimirTestAction_apply, LinearMap.sum_apply]
    rfl
  rw [he, Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← mul_assoc]
  exact R.mul_invariantTestDerivative_mem_rightOperatorOrbitSpan μ a
    (R.mul_invariantTestDerivative_mem_rightOperatorOrbitSpan μ a hb (B.compactBasis i))
    (B.compactBasis i)

end CasimirForm
end Langlands.RealReductive.RealReductiveGroup
