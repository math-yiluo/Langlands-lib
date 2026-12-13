import Langlands.Representation.RealReductive.RankOneCartanConjugation
import Langlands.Representation.RealReductive.RealCartanRankOneSliceMatching
import Langlands.Representation.Archimedean.HarishChandraExponentialSliceFactorUniqueness
import Langlands.Representation.RealReductive.ExponentialComparison
import Langlands.Representation.Archimedean.HarishChandraExponentialSliceEquivariance

/-! # Weighted class functions on the rank-one exponential slice -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open TopologicalSpace MeasureTheory Set
open scoped ContDiff Distributions Manifold Topology
open Langlands.Archimedean Langlands.Geometry.Manifold Langlands.HarmonicAnalysis
  Langlands.LinearLieGroup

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

local notation "𝓘R" => 𝓘(ℝ, R.lieAlgebra)
local notation "HC" => IsHarishChandraClass (G := G) 𝓘R
local notation "IsSplit(" a ")" => IsCompl (LinearMap.range (conjugationDifference 𝓘R a))
  (LinearMap.ker (conjugationDifference 𝓘R a))

private abbrev fixedTangentModule (a : G) : Submodule ℝ R.lieAlgebra :=
  (realAdjointFixedSubalgebra 𝓘R a).toSubmodule

local notation "K(" a ")" => fixedTangentModule (R := R) a

variable [T2Space G]
local notation "Params(" a ")" => (LinearMap.range (conjugationDifference 𝓘R a)) × K(a)

/-- The weighted value of a group function in the fixed exponential slice. -/
def weightedSliceValue (a : G) (L : Params(a) ≃L[ℝ] R.lieAlgebra) (θ : G → ℂ) (X : K(a)) : ℂ :=
  fixedExponentialSliceHalfDensity 𝓘R a L X • θ (translatedCentralizerExponential 𝓘R a X)

theorem weightedSliceValue_eq_exp (a : G) (L : Params(a) ≃L[ℝ] R.lieAlgebra)
    (θ : G → ℂ) (X : K(a)) : weightedSliceValue (R := R) a L θ X =
      fixedExponentialSliceHalfDensity 𝓘R a L X • θ (a * R.exp X.val) := by
  change _ • θ (a * boundarylessExponential (G := G) 𝓘R X.val) = _
  rw [R.boundarylessExponential_eq_exp]

set_option maxHeartbeats 850000 in
theorem weightedSliceValue_adjoint (hc : HC) (a : G) (ha : IsSplit(a))
    (L : Params(a) ≃L[ℝ] R.lieAlgebra) {θ : G → ℂ} (hθ : ∀ x y, IsConj x y → θ x = θ y)
    {g : G} (hg : Commute g a) {X Y : K(a)} (hxy : R.adjoint g X.val = Y.val) :
    weightedSliceValue (R := R) a L θ X = weightedSliceValue (R := R) a L θ Y := by
  have h := fixedExponentialSliceDensity_adjointCoordinates 𝓘R hc a ha L hg (0,X)
  have he : exponentialSliceAdjointCoordinates 𝓘R a ha g (0,X) = (0,Y) := by
    obtain ⟨h₁, h₂⟩ := exponentialSliceAdjointCoordinates_components 𝓘R a ha hg (0,X)
    apply Prod.ext
    · exact Subtype.ext (h₁.trans (map_zero _))
    · exact Subtype.ext (h₂.trans ((R.groupTangentConjugation_eq_adjoint g X.val).trans hxy))
  rw [he] at h
  have hw : fixedExponentialSliceHalfDensity 𝓘R a L X = fixedExponentialSliceHalfDensity 𝓘R a L Y :=
    congrArg Real.sqrt h.symm
  rw [weightedSliceValue_eq_exp, weightedSliceValue_eq_exp, hw]
  congr 1
  apply hθ
  refine isConj_iff.mpr ⟨g, ?_⟩
  rw [← mul_assoc, hg.eq, mul_assoc a, mul_assoc a, ← R.exp_adjoint_eq, hxy]
namespace RealCartanRootTriple

variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)

local notation "Z" => rankOneRootKernel α
local notation "Coord(" hc "," ha ")" => (P.rankOneExponentialSliceCoordinates hh hα hb hc ha)
local notation "H₀" => P.rankOneWallCoroot (b := b)
local notation "E₀" => P.rankOneWallPositive hh hα hb
local notation "F₀" => P.rankOneWallNegative hh hα hb
local notation "a₀" => (b : G)

/-- The two Cartan rays, parametrized by the invariant rather than by distance. -/
def rankOneCartanRay (q : ℝ) : Fin 3 → ℝ :=
  let t := Real.sqrt |q|
  if 0 < q then ![0,0,t] else ![t,-t,0]

set_option maxHeartbeats 1500000 in
/-- On the patch with positive first root coordinate the weighted value
is constant along each regular fiber of the quadratic invariant. -/
theorem weightedSliceValue_eq_cartanRay (hc : HC) (ha : IsSplit(a₀))
    (L : Params(a₀) ≃L[ℝ] R.lieAlgebra) {θ : G → ℂ} (hθ : ∀ x y, IsConj x y → θ x = θ y)
    (z : Z) (x : Fin 3 → ℝ) (hu : 0 < x 0) (hq : x 0 * x 1 + (x 2)^2 ≠ 0) :
    weightedSliceValue (R := R) a₀ L θ (Coord(hc, ha) (z, x)) =
      weightedSliceValue (R := R) a₀ L θ (Coord(hc, ha) (z, rankOneCartanRay (x 0*x 1+(x 2)^2))) := by
  let w : R.lieAlgebra := z.val
  have hz (X : R.fixedSubalgebra a₀) : ⁅(X : R.lieAlgebra),w⁆ = 0 := by
    rw [← lie_skew]
    exact neg_eq_zero.mpr (congrArg Subtype.val
      (P.rankOneRootKernelInclusion_lie_eq_zero hh hα hb z X))
  obtain ⟨g, hg, hgz, he⟩ := exists_adjoint_rankOneNormalVector (R := R) P.isSl2Triple
    (R.mem_fixedSubalgebra.mp (H₀).property) (R.mem_fixedSubalgebra.mp (E₀).property)
    (R.mem_fixedSubalgebra.mp (F₀).property) (hz (H₀)) (hz (E₀)) (hz (F₀)) hu hq
  symm
  apply weightedSliceValue_adjoint hc a₀ ha L hθ hg
  let q := x 0*x 1+(x 2)^2
  have hr : (Coord(hc, ha) (z, rankOneCartanRay q)).val =
      w + rankOneNormalVector (R := R) (H₀).val (E₀).val (F₀).val q := by
    let r := rankOneCartanRay q
    change w + (r 0 • (E₀).val + r 1 • (F₀).val + r 2 • (H₀).val) = _
    by_cases h : 0 < q <;> simp [r, rankOneCartanRay, rankOneNormalVector, h,
      sub_eq_add_neg]
  rw [hr, map_add, hgz]
  exact congrArg (w + ·) he

open private restrictOpen_quadraticEigen from
  Langlands.Representation.Archimedean.HarishChandraExponentialSliceFactorUniqueness

set_option maxHeartbeats 2300000 in
/-- Local weighted formulas on the two Cartan rays imply matching of the
regularized derivatives. The density representation is needed only for tests
in the positive first-root patch away from the cone. -/
theorem eventually_rankOneWallDerivative_eq_of_cartanRay
    [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace K(a₀)] [BorelSpace K(a₀)]
    (μ : Measure Z) [μ.IsAddHaarMeasure] (hc : HC) (ha : IsSplit(a₀))
    (L : Params(a₀) ≃L[ℝ] R.lieAlgebra) {θ : G → ℂ} (hθ : ∀ x y, IsConj x y → θ x = θ y)
    {Ω : Opens K(a₀)} (hΩ : 0 ∈ Ω) {D : 𝓓'(Ω, ℂ)} {ev : ℂ}
    (hD : IsExponentialSliceQuadraticEigenDistribution 𝓘R hc a₀ ha D ev)
    (hval : HasTestIntegralOn (((μ.prod volume).prod volume).map
      ((rankOneNullOrbitModel Z).trans (Coord(hc, ha)))) D
      {X | 0 < (Coord(hc, ha).symm X).2 0 ∧ (rankOneSliceProjection (Coord(hc, ha)) X).2 ≠ 0}
      (weightedSliceValue (R := R) a₀ L θ))
    {F N : Z × ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (hN : ContDiff ℝ ∞ N)
    (hray : ∀ᶠ p in 𝓝 (0 : Z × ℝ), p.2 ≠ 0 →
      Real.sqrt |p.2| • weightedSliceValue (R := R) a₀ L θ
        (Coord(hc, ha) (p.1, rankOneCartanRay p.2)) =
        (if 0 < p.2 then F else N) (p.1, Real.sqrt |p.2|)) :
    ∀ᶠ z in 𝓝 (0 : Z), rankOneWallDerivative F z = rankOneWallDerivative N z := by
  let A := Coord(hc, ha)
  let π := rankOneSliceProjection A
  have hp : Continuous π := by unfold π rankOneSliceProjection; fun_prop
  have h₀ : π 0 = 0 := by simp [π, rankOneSliceProjection]
  have he := (hp.tendsto 0).eventually (h₀.symm ▸ hray)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((show ∀ᶠ X in 𝓝 0, X ∈ Ω from Ω.isOpen.mem_nhds hΩ).and he)
  let V : Opens K(a₀) := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
  have hV : V ≤ Ω := fun _ h => (hball h).1
  have hT := restrictOpen_quadraticEigen 𝓘R hc a₀ hV hD
  refine P.eventually_rankOneWallDerivative_eq_of_exponentialSlice hh hα hb μ hc ha
    (Metric.mem_ball_self hr : (0 : K(a₀)) ∈ V) hT hF hN ?_
  intro f hf
  let j : 𝓓(V, ℝ) →L[ℝ] 𝓓(Ω, ℝ) := TestFunction.monoCLM ℝ
  have hj : (j f : K(a₀) → ℝ) = f := by simp [j, hV]
  change D (j f) = _
  rw [hval (j f) (by rwa [hj]), hj]
  apply integral_congr_ae
  filter_upwards with X
  by_cases hx : X ∈ tsupport f
  · obtain ⟨hu, hq⟩ := hf hx
    have hs := (hball (f.tsupport_subset hx)).2 hq
    have ht := P.weightedSliceValue_eq_cartanRay hh hα hb hc ha L hθ
      (A.symm X).1 (A.symm X).2 hu hq
    change weightedSliceValue (R := R) a₀ L θ (A (A.symm X)) =
      weightedSliceValue (R := R) a₀ L θ (A ((π X).1, rankOneCartanRay (π X).2)) at ht
    rw [A.apply_symm_apply] at ht
    have hn : Real.sqrt |(π X).2| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hq)).ne'
    change _ = _ * rankOneWallDensity F N (π X)
    rw [ht, rankOneWallDensity, ← hs, inv_smul_smul₀ hn]
  · simp [image_eq_zero_of_notMem_tsupport hx]

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
