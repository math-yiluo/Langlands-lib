import Langlands.Representation.RealReductive.TemperedCartanWallCoefficients
import Langlands.Representation.RealReductive.SchmidCartanWallMatching

/-! # Uniqueness and prescription of Cartan wall coefficients -/

open Langlands.Algebra.HarishChandra
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Langlands.Analysis
open Filter TopologicalSpace MeasureTheory Set
open scoped ContDiff Distributions Manifold Topology Classical
open Langlands.Archimedean Langlands.Geometry.Manifold Langlands.HarmonicAnalysis
  Langlands.LinearLieGroup

namespace Langlands.RealReductive
namespace RealReductiveGroup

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
namespace RealCartanRootTriple

variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)

local notation "Z" => rankOneRootKernel α

local notation "H" => R.cartanSliceSubalgebra h
local notation "W" => rootReflectionGroup H
local notation "K" => R.cartanSliceSubalgebra (P.inverseCayleyCartan (And.left hh))

variable [Fintype (rootReflectionGroup (R.cartanSliceSubalgebra h))]
  (Λ : h →ₗ[ℝ] ℂ)
local notation "ν" => R.cartanSliceForm h Λ
local notation "k" => P.inverseCayleyCartan (And.left hh)
local notation "e'" => LieEquiv.toLinearEquiv (R.cartanSliceEquiv k)
local notation "φ" => P.inverseCayleyWeyl (And.left hh)
local notation "μ'" => R.cartanSliceForm k (P.inverseCayleyForm (And.left hh) Λ)

/-- The compact Weyl rates in wall coordinates, indexed by the split Weyl group. -/
def compactWallWeight (w : W) : Z × ℝ →ₗ[ℝ] ℂ :=
  (cartanSliceWeylRate e' μ' (φ w)).toLinearMap.comp (P.compactWallChart hh).toLinearMap

omit [Fintype (rootReflectionGroup (R.cartanSliceSubalgebra h))] in
set_option maxHeartbeats 1300000 in
theorem compactWallWeight_injective (hν : IsRealCorootRegular ν) :
    Function.Injective (P.compactWallWeight hh Λ) := by
  have hi := hν.injective (R.isSplitCartan_cartanSliceSubalgebra h hh.1)
  intro j l he
  apply (φ).injective
  apply cartanSliceWeylRate_injective e' μ' (P.inverseCayley_orbit_injective hh Λ hi)
  ext x
  obtain ⟨p,rfl⟩ := (P.compactWallChart hh).surjective x
  exact LinearMap.congr_fun he p

include hh hα in
set_option maxHeartbeats 1600000 in
theorem compactRayNumerator_unique (hν : IsRealCorootRegular ν) {c d : W → ℂ}
    (he : ∀ᶠ p in 𝓝 (0 : Z × ℝ), 0 < p.2 →
      P.compactRayNumerator ν Finset.univ c p = P.compactRayNumerator ν Finset.univ d p) :
    c = d := by
  have hr (i : ReflectionRoot H) : (ν i.coroot).im = 0 := by
    obtain ⟨x,y,hx,hy,hxy⟩ := i.bracket
    obtain ⟨r,_,he⟩ := hν _ _ ⟨x,y,hx,hy,hxy,i.two⟩
    rw [he,Complex.ofReal_im]
  obtain ⟨r,hr₀,hball⟩ := Metric.mem_nhds_iff.mp he
  have hne : (compactWallHalfBall α r).Nonempty := by
    refine ⟨(0,r/2),?_,half_pos hr₀⟩
    simp [Metric.mem_ball, Prod.norm_def, abs_of_pos hr₀, hr₀]
  let f := P.compactWallWeight hh Λ
  have hsum (a : W → ℂ) (p : Z × ℝ) :
      schmidCartanWallExpansion f a p = P.compactRayNumerator ν Finset.univ a p := by
    apply Finset.sum_congr rfl
    intro w _
    exact congrArg (fun x => a w * Complex.exp x) (P.inverseCayley_compactWallChart_rate hh hα Λ hr w p)
  have heq : EqOn (schmidCartanWallExpansion f c) (schmidCartanWallExpansion f d)
      (compactWallHalfBall α r) := by
    intro p hp
    rw [hsum,hsum]
    exact hball hp.1 hp.2
  funext j
  have hj := schmidCartanWallExpansion_fiber_sum_eq_of_eqOn f c d
    (isOpen_compactWallHalfBall r) hne heq j
  have hi : Function.Injective f := P.compactWallWeight_injective hh Λ hν
  have hfilter : Finset.univ.filter (fun w => f w = f j) = {j} := by
    ext w
    simp [hi.eq_iff]
  simpa [hfilter] using hj

set_option maxHeartbeats 1300000 in
theorem HasMatchedWallCoefficients.eq_of_compactRay (hν : IsRealCorootRegular ν)
    {θ : G → ℂ} {X : H} {B : SortedWeightBasis H X} {C : WeightBasis H}
    {Y : K} {B' : SortedWeightBasis K Y} {C' : WeightBasis K} {c d : W → ℂ}
    (hc : P.HasMatchedWallCoefficients hh hα Λ b θ B C B' C' c)
    (hd : HasRayCharacterFormula b P.compactDirection θ
      (P.compactWallDenominator hh B' b (C'.rho Y)) (P.compactRayNumerator ν Finset.univ d)) :
    c = d := by
  apply P.compactRayNumerator_unique hh hα Λ hν
  filter_upwards [hc.1,hd] with p hp hq
  exact fun ht => (hp ht).symm.trans (hq ht)

variable [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

include hb in
set_option maxHeartbeats 1800000 in
/-- For a regular tempered character, any prescribed compact formula determines
both expansions with precisely the given coefficients. -/
theorem hasMatchedWallCoefficients_iff_of_tempered
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (hR : R.IsConnectedRealPoints) (h₀ : R.zeroGroup = ⊤) (hk : (b : G) ∈ R.maximalCompact)
    {X : H} (B : SortedWeightBasis H X) (hX : IsRealRegular H X) (C : WeightBasis H)
    {Y : K} (B' : SortedWeightBasis K Y) (hY : IsRealRegular K Y) (C' : WeightBasis K)
    (hν : IsRealCorootRegular ν) {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
    {π : HilbertRepresentation G} {Θ : R.zeroGroup → ℂ}
    (hirr : π.IsIrreducible) (ht : IsTempered R π μ) (hΘ : IsRegularCharacterFunction π 1 μ Θ)
    (hχ : HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R π.toFrechet)
      (R.cartanSliceParameterCharacter hh.1 ν)) (c : W → ℂ) :
    P.HasMatchedWallCoefficients hh hα Λ b (Θ ∘ (R.fullSliceEquiv h₀).symm) B C B' C' c ↔
    HasRayCharacterFormula b P.compactDirection (Θ ∘ (R.fullSliceEquiv h₀).symm)
      (P.compactWallDenominator hh B' b (C'.rho Y)) (P.compactRayNumerator ν Finset.univ c) := by
  refine ⟨fun h => h.1, fun hc => ?_⟩
  obtain ⟨d,hd⟩ := P.exists_matchedWallCoefficients_of_tempered hh hα hb Λ hR h₀ hk
    B hX C B' hY C' hν hirr ht hΘ hχ
  rw [← HasMatchedWallCoefficients.eq_of_compactRay P hh hα Λ hν hd hc]
  exact hd

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
