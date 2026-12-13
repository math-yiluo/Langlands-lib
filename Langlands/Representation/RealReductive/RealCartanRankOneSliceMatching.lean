import Langlands.HarmonicAnalysis.Distribution.NormalizedOpenChartIntegral
import Langlands.Representation.RealReductive.RealCartanRankOneRadial
import Langlands.Representation.Archimedean.RankOneWallDensity

/-! # Normal derivative matching on a rank-one exponential slice -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open TopologicalSpace MeasureTheory Set
open scoped ContDiff Distributions Manifold Topology
open Langlands.Archimedean Langlands.Geometry.Manifold Langlands.HarmonicAnalysis
  Langlands.LinearLieGroup

namespace Langlands.Archimedean

variable {Z E : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] (A : (Z × (Fin 3 → ℝ)) ≃L[ℝ] E)
  {Ω : Opens E}

/-- The central coordinate and the quadratic invariant in a rank-one triple. -/
def rankOneSliceProjection (y : E) : Z × ℝ :=
  let p := A.symm y
  (p.1, p.2 0 * p.2 1 + (p.2 2)^2)

theorem rankOneSliceProjection_chart {p : (Z × ℝ) × (Fin 2 → ℝ)}
    (hp : p ∈ (rankOneNullOrbitChart A Ω).source) :
    rankOneSliceProjection A (rankOneNullOrbitChart A Ω p) = p.1 := by
  have hu := ((mem_rankOneNullOrbitChart_source A Ω p).mp hp).1.ne'
  simp [rankOneSliceProjection, rankOneNullOrbitChart_apply, mul_div_cancel₀ _ hu]

variable [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure Z) [μ.IsAddHaarMeasure]

/-- An integral formula on the side with positive first root coordinate,
away from the null cone. The measure is transported by the linear model. -/
def HasRankOneSliceIntegral (D : 𝓓'(Ω, ℂ)) (P N : Z × ℝ → ℂ) : Prop :=
  HasTestIntegralOn (((μ.prod volume).prod volume).map ((rankOneNullOrbitModel Z).trans A)) D
    {y | 0 < (A.symm y).2 0 ∧ (rankOneSliceProjection A y).2 ≠ 0}
    (rankOneWallDensity P N ∘ rankOneSliceProjection A)

set_option maxHeartbeats 900000 in
/-- In a null orbit box the formula descends to tests away from the zero
quadratic level in the base. -/
theorem hasTestIntegralOn_of_rankOneSliceIntegral {D : 𝓓'(Ω, ℂ)} {P N : Z × ℝ → ℂ}
    (hD : HasRankOneSliceIntegral A μ D P N) (hp : Continuous P) (hn : Continuous N)
    {W : Opens (Z × ℝ)} {l r : ℝ} (hlr : l < r)
    (hbox : productTestDomain W (openIntervalBox 2 l r) ≤ chartSource (rankOneNullOrbitChart A Ω))
    {S : 𝓓'(W, ℂ)}
    (hS : ∀ f, jacobianNormalizedOpenChartDistribution (contDiffOn_rankOneNullOrbitChart A Ω)
      ((contDiff_rankOneNullOrbitChart_symm A Ω).contDiffOn)
      ((rankOneNullOrbitModel Z).trans A) hbox (rankOneNullOrbitChart_target_subset A Ω) D f =
        S (productFiberIntegralTest volume f)) :
    HasTestIntegralOn (μ.prod volume) S {x : Z × ℝ | x.2 ≠ 0} (rankOneWallDensity P N) := by
  obtain ⟨m, hm⟩ := exists_between hlr
  have hne : (openIntervalBox 2 l r : Set (Fin 2 → ℝ)).Nonempty :=
    ⟨fun _ => m, mem_openIntervalBox.mpr (fun _ => hm)⟩
  refine HasTestIntegralOn.of_productFiberIntegralTest ?_ hS
    ((locallyIntegrable_rankOneWallDensity μ hp hn).locallyIntegrableOn _) hne
  refine HasTestIntegralOn.normalizedChart _ _ _ _ _ _ hD ?_ ?_
  · intro p h
    have hs := hbox h.1
    have hu := ((mem_rankOneNullOrbitChart_source A Ω p).mp hs).1
    refine ⟨?_, ?_⟩
    · rw [rankOneNullOrbitChart_apply, ContinuousLinearEquiv.symm_apply_apply]
      exact hu
    · rw [rankOneSliceProjection_chart A hs]
      exact h.2
  · intro p h
    simp only [Function.comp_apply, rankOneSliceProjection_chart A (hbox h.1)]

end Langlands.Archimedean

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "HC" => IsHarishChandraClass (G := G) I
local notation "IsSplit(" a ")" => IsCompl (LinearMap.range (conjugationDifference I a))
  (LinearMap.ker (conjugationDifference I a))

private abbrev fixedTangentModule (a : G) : Submodule ℝ R.lieAlgebra :=
  (realAdjointFixedSubalgebra I a).toSubmodule

local notation "K(" a ")" => fixedTangentModule (R := R) a

namespace RealCartanRootTriple

variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)

local notation "Z" => rankOneRootKernel α
local notation "Coord(" hc "," ha ")" => (P.rankOneExponentialSliceCoordinates hh hα hb hc ha)
local notation "C(" hc ")" => (rankOneExponentialSliceCentralForm (α := α) b hc)
local notation "hC(" hc "," ha ")" => (P.rankOneExponentialSliceCentralForm_nondegenerate hh hα hb hc ha)
local notation "c(" hc ")" => (P.rankOneExponentialSlicePairing hh hα hb hc)

set_option maxHeartbeats 1500000 in
/-- The weighted slice equation and formulas away from the null cone suffice
for matching of the two regularized normal derivatives near the central origin. -/
theorem eventually_rankOneWallDerivative_eq_of_exponentialSlice
    [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace K((b : G))] [BorelSpace K((b : G))]
    (μ : Measure Z) [μ.IsAddHaarMeasure]
    (hc : HC) (ha : IsSplit((b : G))) {Ω : Opens K((b : G))} (hΩ : 0 ∈ Ω)
    {D : 𝓓'(Ω, ℂ)} {ev : ℂ}
    (hD : IsExponentialSliceQuadraticEigenDistribution I hc (b : G) ha D ev)
    {F N : Z × ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (hN : ContDiff ℝ ∞ N)
    (hreg : HasRankOneSliceIntegral (Coord(hc, ha)) μ D F N) :
    ∀ᶠ z in 𝓝 (0 : Z), rankOneWallDerivative F z = rankOneWallDerivative N z := by
  obtain ⟨U, V, l, r, hU, hV, -, hlr, hbox, S, hS, he⟩ :=
    P.exists_rankOneExponentialSliceRadialFactor hh hα hb hc ha hΩ hD
  have hi := hasTestIntegralOn_of_rankOneSliceIntegral (Coord(hc, ha)) μ hreg
    hF.continuous hN.continuous hlr hbox hS
  have hk : (2 * c(hc))⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero (by norm_num)
    (P.rankOneExponentialSlicePairing_ne_zero hh hα hb hc ha))
  exact Filter.eventually_of_mem (U.isOpen.mem_nhds hU) fun _ hz =>
    rankOneWallDerivative_eqOn_of_integral μ (C(hc)) (hC(hc, ha)) hk ev S he hV hF hN hi hz

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
