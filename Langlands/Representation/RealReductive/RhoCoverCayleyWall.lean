import Langlands.Representation.RealReductive.CartanSliceWeylNumerator
import Langlands.Representation.RealReductive.DiscreteSeriesCayleyWall
import Langlands.Representation.RealReductive.RhoCoverCharacterDescent
import Langlands.Representation.RealReductive.EllipticCartanCompactRootStabilizer

/-! # Cayley wall matching from a full Cartan Weyl numerator -/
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
local notation "hk'" => P.isThetaStableCartan_inverseCayleyCartan hh

include hα hb in
set_option maxHeartbeats 2600000 in
/-- Compare any slice expansion on the adjacent Cartan with the compact
germ in split Weyl indices. -/
theorem eq_wallCoefficient_of_slice {J : Type*} [Fintype J] (h₀ : R.zeroGroup = ⊤)
    {Y : K} (D : SortedWeightBasis K Y) (F : WeightBasis K)
    {θ : G → ℂ} (f : J → k →ₗ[ℝ] ℂ) (d : J → ℂ)
    (hf : ∀ y : k, R.IsRegular ((b : G) * R.cartanSlice k y) →
      R.cartanSliceDenominator D F (P.compactWallPoint hh hα hb) y *
        θ ((b : G) * R.cartanSlice k y) = ∑ j, d j * Complex.exp (f j y))
    (hν : IsRealCorootRegular ν) {c : W → ℂ}
    (hc : HasRayCharacterFormula b P.compactDirection θ
      (P.compactWallDenominator hh D b (F.rho Y)) (P.compactRayNumerator ν Finset.univ c)) :
    c = fun w => ∑ j ∈ Finset.univ.filter (fun j =>
      (f j).comp (P.compactWallChart hh).toLinearMap = P.compactWallWeight hh Λ w), d j := by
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
  let g (j : J) := (f j).comp (P.compactWallChart hh).toLinearMap
  funext w
  refine wallCoefficient_eq_sum_of_eqOn _ g c d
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
  have hy : R.IsRegular ((b : G) * R.cartanSlice k y) := hreg y ⟨p, ⟨hp',hp.2⟩, rfl⟩
  have hd : P.compactWallDenominator hh D b (F.rho Y) p = R.cartanSliceDenominator D F b' y :=
    cartanChamberDenominator_eq_slice D F b' hk' y
  rw [hd]
  exact hf y hy

variable [Fintype (R.cartanWeylGroup (P.inverseCayleyCartan hh.1))]
  (hI : R.IsInnerType) (lam : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)
  {Y : R.cartanSliceSubalgebra (P.inverseCayleyCartan hh.1)}
  (D : SortedWeightBasis (R.cartanSliceSubalgebra (P.inverseCayleyCartan hh.1)) Y)
local notation "S" => R.cartanSlicePositiveRoots D
local notation "L" => R.rhoCover k S

/-- Full Cartan Weyl coefficients grouped by their linear form in the wall chart. -/
def rhoCoverWallCoefficient (η : L →* ℂˣ) (a : ℂ) (q : L) (w : W) : ℂ :=
  ∑ j ∈ Finset.univ.filter (fun j : R.cartanWeylGroup k =>
    (R.sliceWeylRate hI hk' lam j).comp (P.compactWallChart hh).toLinearMap =
      P.compactWallWeight hh Λ w), R.sliceWeylCoefficient D hI hk' η a q j

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

include hb in
set_option maxHeartbeats 3200000 in
/-- A tempered trace with an alternating expansion on the adjacent Cartan
has the full positive split ray formula, at any lift of the wall point. -/
theorem hasMatchedWallCoefficients_of_weylAlternatingExpansion
    (hR : R.IsConnectedRealPoints) (h₀ : R.zeroGroup = ⊤) (hk : (b : G) ∈ R.maximalCompact)
    {X : H} (B : SortedWeightBasis H X) (hX : IsRealRegular H X) (C : WeightBasis H)
    (hY : IsRealRegular K Y) (F : WeightBasis K) (hν : IsRealCorootRegular ν)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {π : HilbertRepresentation G} {Θ : R.zeroGroup → ℂ}
    (hirr : π.IsIrreducible) (htemp : IsTempered R π μ) (hΘ : IsRegularCharacterFunction π 1 μ Θ)
    (hχ : HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R π.toFrechet)
      (R.cartanSliceParameterCharacter hh.1 ν))
    {η : L →* ℂˣ} {a : ℂ} (hη : R.IsRhoCoverDifferential k S η lam)
    (hf : R.IsWeylAlternatingExpansion k S Θ η a) (q : L)
    (hq : q.val.1 = P.compactWallPoint hh hα hb) :
    P.HasMatchedWallCoefficients hh hα Λ b (Θ ∘ (R.fullSliceEquiv h₀).symm) B C D F
      (P.rhoCoverWallCoefficient hh Λ hI lam D η a q) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : SecondCountableTopology G := R.secondCountableTopology
  let : T2Space G := R.t2Space
  obtain ⟨c,hc⟩ := P.exists_matchedWallCoefficients_of_tempered hh hα hb Λ hR h₀ hk
    B hX C D hY F hν hirr htemp hΘ hχ
  have he : c = P.rhoCoverWallCoefficient hh Λ hI lam D η a q := by
    apply P.eq_wallCoefficient_of_slice hh hα hb Λ h₀ D F (R.sliceWeylRate hI hk' lam)
      (R.sliceWeylCoefficient D hI hk' η a q) _ hν hc.1
    intro y hy
    have hy' : R.IsRegular ((q.val.1 : G) * R.cartanSlice k y) := by rw [hq]; exact hy
    have h := R.cartanSliceNumerator_of_weylAlternatingExpansion D hI hk' F hR h₀ hη hf q y hy'
    rw [hq] at h
    exact h
  exact he ▸ hc

omit [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] in
private theorem compact_point {t : LieSubalgebra ℝ R.lieAlgebra} (ht : R.IsCompactCartan t)
    (a : R.cartanSubgroup t) : (a : G) ∈ R.maximalCompact := by
  obtain ⟨e, he⟩ := R.exists_cartanSubgroupPolar ht.isThetaStableCartan
  obtain ⟨⟨u, X⟩, rfl⟩ := e.surjective a
  have hX : (X : R.lieAlgebra) = 0 :=
    (Submodule.disjoint_def.mp R.isCompl_realKAlgebra_pSpace.disjoint) _
      (ht.2 X.2.1) X.2.2.1
  rw [he, hX, R.exp_zero, mul_one]
  exact u.2.2

local notation "τ" => P.splitWallParameter hh lam
include hb in
set_option maxHeartbeats 3200000 in
/-- For a genuine character of regular differential on the compact adjacent
Cartan, the split parameter and the regularity needed for matching follow
by Cayley pullback. No connectedness of the underlying space is assumed. -/
theorem exists_matchedWallCoefficients_of_genuine
    (hR : R.IsConnectedRealPoints) (h₀ : R.zeroGroup = ⊤) (ht : R.IsCompactCartan k)
    {X : H} (B : SortedWeightBasis H X) (hX : IsRealRegular H X) (C : WeightBasis H)
    (hY : IsRealRegular K Y) (F : WeightBasis K) (hr : R.IsRegularParameter k lam)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {π : HilbertRepresentation G} {Θ : R.zeroGroup → ℂ}
    (hirr : π.IsIrreducible) (hd : IsDiscreteSeries R π μ) (hΘ : IsRegularCharacterFunction π 1 μ Θ)
    (hχ : HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R π.toFrechet)
      (R.cartanSliceParameterCharacter ht.1 (R.cartanSliceForm k lam)))
    {η : L →* ℂˣ} {a : ℂ} (hg : R.IsGenuineRhoCoverCharacter k S η)
    (hη : R.IsRhoCoverDifferential k S η lam) (hf : R.IsWeylAlternatingExpansion k S Θ η a) :
    ∃ q : L, q.val.1 = P.compactWallPoint hh hα hb ∧
      P.HasMatchedWallCoefficients hh hα τ b (Θ ∘ (R.fullSliceEquiv h₀).symm) B C D F
        (P.rhoCoverWallCoefficient hh τ hI lam D η a q) := by
  obtain ⟨q,hq⟩ := R.rhoCoverProjection_surjective k S (P.compactWallPoint hh hα hb)
  have hi (y : k) : (lam y).re = 0 := by
    obtain ⟨z₀,rfl⟩ := exists_cartanZeroToCartan_eq (R := R) (Y := y)
      ((R.mem_lieZeroGroup_iff_exp _).mpr (h₀.ge trivial))
    exact re_apply_cartanZeroToCartan_eq_zero_of_isRhoCoverDifferential hR hI
      ht.isEllipticCartan (R.isCartanPositiveSystem_slice D hk') hg hη z₀
  have hreg := (P.splitWallParameter_coroots hh ht).regular ht hr hi
  have hχ' : HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R π.toFrechet)
      (R.cartanSliceParameterCharacter hh.1 (R.cartanSliceForm h τ)) := by
    rw [← P.inverseCayleyForm_character hh.1 τ, P.inverseCayleyForm_splitWallParameter hh lam]
    exact hχ
  exact ⟨q, hq, P.hasMatchedWallCoefficients_of_weylAlternatingExpansion hh hα hb τ hI lam D
    hR h₀ (compact_point ht (P.compactWallPoint hh hα hb)) B hX C hY F hreg hirr
    (isTempered_of_isDiscreteSeries hd) hΘ hχ' hη hf q hq⟩

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
