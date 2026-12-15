import Langlands.Representation.RealReductive.CartanWallWeylExtension
import Langlands.Representation.RealReductive.RealCartanWallNumeratorMatching
import Langlands.Representation.RealReductive.RealCartanWallCharts
import Langlands.Representation.RealReductive.CartanWallRegularChart

/-! # Matching of the absolute Weyl numerators for unitary characters -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Langlands.Analysis Langlands.Archimedean Langlands.Geometry.Manifold Langlands.LinearLieGroup
open scoped ContDiff Manifold

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)

open LieModule Langlands.Algebra Langlands.Algebra.HarishChandra Filter Set MeasureTheory
open scoped _root_.Topology
open Langlands.HarmonicAnalysis

/-- One-sided smooth representatives with equal normal derivatives along the wall. -/
def HasMatchingRayValues {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f n : E × ℝ → ℂ) : Prop :=
  ∃ F N : E × ℝ → ℂ, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ N ∧
    (∀ᶠ p in 𝓝 (0 : E × ℝ), 0 < p.2 → f p = F p) ∧
    (∀ᶠ p in 𝓝 (0 : E × ℝ), 0 < p.2 → n p = N p) ∧
    ∀ᶠ z in 𝓝 (0 : E), rankOneWallDerivative F z = rankOneWallDerivative N z

private theorem ray_differentiable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E × ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (z : E) :
    DifferentiableAt ℝ (fun t : ℝ => F (z,t)) 0 :=
  (hF.differentiable (by simp) _).comp 0 ((differentiableAt_const z).prodMk differentiableAt_id)

namespace RealCartanRootTriple

variable {R} {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)

local notation "Z" => rankOneRootKernel α
local notation "b₀" => ((b : R.zeroGroup) : G)
local notation "𝔱" => P.inverseCayleyCartan (And.left hh)
local notation "s(" p ")" => b₀ * R.cartanSlice h (P.splitWallChart p)
local notation "k(" p ")" => b₀ * R.cartanSlice 𝔱 (P.compactWallChart hh p)

/-- Both Cartans use the same positive discriminant factor. -/
def HasWeylWallMatching (b : R.cartanSubgroup h) (θ : G → ℂ) : Prop :=
  HasMatchingRayValues
    (fun p => R.weylWeightedValue θ ((b : G) * R.cartanSlice h (P.splitWallChart p)))
    (fun p => R.weylWeightedValue θ ((b : G) * R.cartanSlice 𝔱 (P.compactWallChart hh p)))

variable [T2Space G] [ConnectedSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

include hh hα hb in
omit [ConnectedSpace G] in
set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2400000 in
theorem matching_weylWeightedValue_of_casimir (h₀ : R.zeroGroup = ⊤)
    {θ : G → ℂ} (hθ : R.HasRegularCasimirRepresentative θ) {F N : Z × ℝ → ℂ}
    (hF : ContDiff ℝ ∞ F) (hN : ContDiff ℝ ∞ N)
    (hs : ∀ᶠ p in 𝓝 (0 : Z × ℝ), 0 < p.2 → R.weylWeightedValue θ (s(p)) = F p)
    (hk : ∀ᶠ p in 𝓝 (0 : Z × ℝ), 0 < p.2 → R.weylWeightedValue θ (k(p)) = N p) :
    ∀ᶠ z in 𝓝 (0 : Z), rankOneWallDerivative F z = rankOneWallDerivative N z := by
  have ht := P.isThetaStableCartan_inverseCayleyCartan hh
  obtain ⟨C⟩ := (R.isSplitCartan_cartanSliceSubalgebra h hh.1).nonempty_weightBasis
  obtain ⟨X,hX⟩ := C.exists_isRealRegular
  obtain ⟨B⟩ := (R.isSplitCartan_cartanSliceSubalgebra h hh.1).nonempty_sortedWeightBasis hX
  obtain ⟨hc,ha,L,Φ,heq,hmatch⟩ := P.hasRankOneRayMatching_of_casimir hh hα hb B hθ
  let c : ℂ := rankOneWallScale (b := b) ha L
  have hc' : c ≠ 0 := Complex.ofReal_ne_zero.mpr (rankOneWallScale_pos (b := b) ha L).ne'
  have hsr := (P.isCartanWallChart_split hα hb).regular h₀ hh
  have hkr := (P.isCartanWallChart_compact hh hα hb (b' := P.compactWallPoint hh hα hb) rfl).regular h₀ ht
  have he : Tendsto (fun p : Z × ℝ => (p.1, Real.sqrt |p.2|)) (𝓝 0) (𝓝 0) := by
    have ht' : Continuous (fun p : Z × ℝ => (p.1, Real.sqrt |p.2|)) :=
      continuous_fst.prodMk continuous_snd.abs.sqrt
    simpa using! ht'.tendsto 0
  have hm : ∀ᶠ z in 𝓝 (0 : Z), rankOneWallDerivative (fun p => c * F p) z =
      rankOneWallDerivative (fun p => c * N p) z := by
    refine hmatch _ _ (contDiff_const.mul hF) (contDiff_const.mul hN) ?_
    filter_upwards [he.eventually hs, he.eventually hk, he.eventually hsr, he.eventually hkr]
      with p hs' hk' hsr' hkr' hq
    have hp := Real.sqrt_pos.mpr (abs_pos.mpr hq)
    let t := Real.sqrt |p.2|
    by_cases hsign : 0 < p.2
    · simp only [rankOneCartanRay, hsign, ite_true]
      have hv := P.smul_weightedSliceValue_eq_weyl hh hα hb hc ha L Φ p.1 ![0,0,t] hp
        (by simp [t, Real.sq_sqrt (abs_nonneg _)])
      have hv' : b₀ * R.exp (P.rankOneWallVector p.1 ![0,0,t]) = s((p.1,t)) := by
        simp [rankOneWallVector,cartanSlice,splitWallChart_apply]
      dsimp only at hv
      rw [hv', show Φ (s((p.1,t))) = θ (s((p.1,t))) from heq (hsr' hp.ne')] at hv
      exact hv.trans (congrArg (c * ·) (hs' hp))
    · simp only [rankOneCartanRay, hsign, ite_false]
      have hv := P.smul_weightedSliceValue_eq_weyl hh hα hb hc ha L Φ p.1 ![t,-t,0] hp
        (by simp [← sq,t, Real.sq_sqrt (abs_nonneg _)])
      have hv' : b₀ * R.exp (P.rankOneWallVector p.1 ![t,-t,0]) = k((p.1,t)) := by
        simp [rankOneWallVector,cartanSlice,compactWallChart_apply,compactDirection,sub_eq_add_neg]
      dsimp only at hv
      rw [hv', show Φ (k((p.1,t))) = θ (k((p.1,t))) from heq (hkr' hp.ne')] at hv
      exact hv.trans (congrArg (c * ·) (hk' hp))
  filter_upwards [hm] with z hz
  unfold rankOneWallDerivative at hz ⊢
  rw [deriv_const_mul c (ray_differentiable hF z), deriv_const_mul c (ray_differentiable hN z)] at hz
  exact mul_left_cancel₀ hc' hz

include hh hα hb in
set_option maxHeartbeats 1400000 in
theorem hasWeylWallMatching_of_unitary (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {π : HilbertRepresentation G} {Θ : R.zeroGroup → ℂ}
    (hirr : π.IsIrreducible) (hu : π.IsUnitary) (hΘ : IsRegularCharacterFunction π 1 μ Θ) :
    P.HasWeylWallMatching hh b (Θ ∘ (R.fullSliceEquiv h₀).symm) := by
  have ht := P.isThetaStableCartan_inverseCayleyCartan hh
  have hsr := (P.isCartanWallChart_split hα hb).regular h₀ hh
  have hkr := (P.isCartanWallChart_compact hh hα hb (b' := P.compactWallPoint hh hα hb) rfl).regular h₀ ht
  obtain ⟨F,hF,hf⟩ := R.exists_smooth_weylWeightedValue_of_unitary R.isInnerType_of_connectedSpace
    h₀ hirr hu hΘ hh b P.splitWallChart.toLinearMap (hsr.mono fun p hp ht => hp ht.ne')
  obtain ⟨N,hN,hn⟩ := R.exists_smooth_weylWeightedValue_of_unitary R.isInnerType_of_connectedSpace
    h₀ hirr hu hΘ ht (P.compactWallPoint hh hα hb) (P.compactWallChart hh).toLinearMap
    (hkr.mono fun p hp ht => hp ht.ne')
  exact ⟨F,N,hF,hN,hf,hn,P.matching_weylWeightedValue_of_casimir hh hα hb h₀
    (R.hasRegularCasimirRepresentative_of_unitary h₀ hs hirr hu hΘ) hF hN hf hn⟩

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
