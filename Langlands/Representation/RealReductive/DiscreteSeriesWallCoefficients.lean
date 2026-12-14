import Langlands.Representation.RealReductive.TemperedCartanWallUniqueness
import Langlands.Representation.RealReductive.DiscreteSeriesChamberNumerator

/-! # The split wall coefficients of a discrete series character -/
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

/-- Compare exponential sums with different index sets on an open patch.
The first family has no repetitions, while the second may have them. -/
theorem wallCoefficient_eq_sum_of_eqOn {J L V : Type*} [Fintype J] [Fintype L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : J → V →ₗ[ℝ] ℂ) (g : L → V →ₗ[ℝ] ℂ) (c : J → ℂ) (d : L → ℂ)
    (hi : Function.Injective f) {U : Set V} (ho : IsOpen U) (hne : U.Nonempty)
    (he : EqOn (schmidCartanWallExpansion f c) (schmidCartanWallExpansion g d) U) (j : J) :
    c j = ∑ l ∈ Finset.univ.filter (fun l => g l = f j), d l := by
  have h : EqOn (schmidCartanWallExpansion (Sum.elim f g) (Sum.elim c 0))
      (schmidCartanWallExpansion (Sum.elim f g) (Sum.elim 0 d)) U := by
    intro x hx
    simpa [schmidCartanWallExpansion, Fintype.sum_sum_type] using he hx
  have hj := schmidCartanWallExpansion_fiber_sum_eq_of_eqOn _ _ _ ho hne h (Sum.inl j)
  simp only [Finset.sum_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, ite_self, Finset.sum_const_zero, zero_add, add_zero, hi.eq_iff] at hj
  simpa [Finset.sum_filter] using hj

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
local notation "J" => R.compactWeylGroup k
variable [Fintype (R.compactWeylGroup (P.inverseCayleyCartan hh.1))]
  (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1))
  (lam : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)

/-- Collect the signed compact terms at the weight of a given split Weyl index. -/
def discreteSeriesWallCoefficient (x : k) (w : W) : ℂ :=
  ∑ j ∈ Finset.univ.filter (fun j : J =>
    (discreteSeriesWeylRate ht lam j).comp (P.compactWallChart hh).toLinearMap =
      P.compactWallWeight hh Λ w), discreteSeriesChamberCoefficient ht lam x j

include hα hb in
set_option maxHeartbeats 2600000 in
theorem eq_discreteSeriesWallCoefficient (h₀ : R.zeroGroup = ⊤)
    {Y : k} (D : R.CompactCartanSliceBasis k Y)
    (hpos : R.positiveRootsOfForm k lam = R.positiveRootsOf k Y)
    {Θ : R.zeroGroup → ℂ} (hΘ : R.IsDiscreteSeriesCharacterFormula k lam Θ)
    (x : k) (hx : R.exp (x : R.lieAlgebra) = (b : G)) (hν : IsRealCorootRegular ν)
    {c : W → ℂ} (hc : HasRayCharacterFormula b P.compactDirection (Θ ∘ (R.fullSliceEquiv h₀).symm)
      (P.compactWallDenominator hh D.basis b (D.toWeightBasis.rho (R.cartanSliceChamber k Y)))
      (P.compactRayNumerator ν Finset.univ c)) :
    c = P.discreteSeriesWallCoefficient hh Λ ht lam x := by
  have hr (i : ReflectionRoot H) : (ν i.coroot).im = 0 := by
    obtain ⟨u,v,hu,hv,huv⟩ := i.bracket
    obtain ⟨r,_,he⟩ := hν _ _ ⟨u,v,hu,hv,huv,i.two⟩
    rw [he,Complex.ofReal_im]
  obtain ⟨r,hr₀,hreg⟩ := P.exists_regular_compactWallHalfBall hh hα hb h₀
  unfold HasRayCharacterFormula at hc
  obtain ⟨s,hs,hball⟩ := Metric.mem_nhds_iff.mp (hc.and (Metric.ball_mem_nhds _ hr₀))
  have hne : (compactWallHalfBall α s).Nonempty := by
    refine ⟨(0,s/2),?_,half_pos hs⟩
    simp [Metric.mem_ball, Prod.norm_def, abs_of_pos hs, hs]
  let g (j : J) := (discreteSeriesWeylRate ht lam j).comp (P.compactWallChart hh).toLinearMap
  funext w
  refine wallCoefficient_eq_sum_of_eqOn _ g c (discreteSeriesChamberCoefficient ht lam x)
    (P.compactWallWeight_injective hh Λ hν) (isOpen_compactWallHalfBall s) hne ?_ w
  intro p hp
  obtain ⟨hform,hp'⟩ := hball hp.1
  have hsum : schmidCartanWallExpansion (P.compactWallWeight hh Λ) c p =
      P.compactRayNumerator ν Finset.univ c p := by
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun z => c j * Complex.exp z) (P.inverseCayley_compactWallChart_rate hh hα Λ hr j p)
  rw [hsum, ← hform hp.2]
  let b' := P.compactWallPoint hh hα hb
  let y := P.compactWallChart hh p
  have hy : R.IsRegular ((b' : G) * R.cartanSlice k y) := hreg y ⟨p, ⟨hp',hp.2⟩, rfl⟩
  have hd : P.compactWallDenominator hh D.basis b (D.toWeightBasis.rho (R.cartanSliceChamber k Y)) p =
      R.cartanSliceDenominator D.basis D.toWeightBasis b' y :=
    cartanChamberDenominator_eq_slice D.basis D.toWeightBasis b'
      (P.isThetaStableCartan_inverseCayleyCartan hh) y
  rw [hd]
  exact discreteSeries_slice_numerator ht D h₀ hpos hΘ b' x hx y hy

variable [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

include hb in
set_option maxHeartbeats 2600000 in
/-- The signed compact Weyl formula determines the numerator on the whole
positive split tube by subtraction at reflected indices. -/
theorem hasMatchedWallCoefficients_of_discreteSeriesFormula
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (hR : R.IsConnectedRealPoints) (h₀ : R.zeroGroup = ⊤) (hk : (b : G) ∈ R.maximalCompact)
    {X : H} (B : SortedWeightBasis H X) (hX : IsRealRegular H X) (C : WeightBasis H)
    {Y : k} (D : R.CompactCartanSliceBasis k Y)
    (hpos : R.positiveRootsOfForm k lam = R.positiveRootsOf k Y)
    (x : k) (hx : R.exp (x : R.lieAlgebra) = (b : G)) (hν : IsRealCorootRegular ν)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {π : HilbertRepresentation G} {Θ : R.zeroGroup → ℂ}
    (hirr : π.IsIrreducible) (htemp : IsTempered R π μ) (hΘ : IsRegularCharacterFunction π 1 μ Θ)
    (hχ : HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R π.toFrechet)
      (R.cartanSliceParameterCharacter hh.1 ν))
    (hf : R.IsDiscreteSeriesCharacterFormula k lam Θ) :
    P.HasMatchedWallCoefficients hh hα Λ b (Θ ∘ (R.fullSliceEquiv h₀).symm) B C D.basis
      D.toWeightBasis (P.discreteSeriesWallCoefficient hh Λ ht lam x) := by
  obtain ⟨c,hc⟩ := P.exists_matchedWallCoefficients_of_tempered hh hα hb Λ hR h₀ hk
    B hX C D.basis D.isRealRegular D.toWeightBasis hν hirr htemp hΘ hχ
  rw [← P.eq_discreteSeriesWallCoefficient hh hα hb Λ ht lam h₀ D hpos hf x hx hν hc.1]
  exact hc

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
