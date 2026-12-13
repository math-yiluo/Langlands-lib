import Langlands.Representation.RealReductive.RealCartanCasimirMatching
import Langlands.Representation.RealReductive.RealCartanRootCayley
import Langlands.Representation.RealReductive.SchmidCartanRadialMatching
import Langlands.Representation.RealReductive.RealCartanChamberEstimate

/-! # Matching of exponential Weyl numerators on the two sides of a real wall -/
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
local notation "Fixed(" a ")" => realAdjointFixedSubalgebra I a
local notation "Orbit(" a ")" => LinearMap.range (conjugationDifference I a)

namespace RealCartanRootTriple

variable {R} {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)

local notation "HC" => IsHarishChandraClass (G := G) I
local notation "IsSplit(" a ")" => IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))
local notation "Z" => rankOneRootKernel α
local notation "A(" hc "," ha ")" => (P.rankOneExponentialSliceCoordinates hh hα hb hc ha)
local notation "V" => (Fin 3 → ℝ)
local notation "b₀" => ((b : R.zeroGroup) : G)

open LieModule Langlands.Algebra Langlands.Algebra.HarishChandra Filter Set MeasureTheory
open scoped _root_.Topology
open Langlands.HarmonicAnalysis

local notation "H" => R.cartanSliceSubalgebra h
local notation "W" => rootReflectionGroup H

/-- The exponential numerator in wall coordinates. The normal parameter is
`2` on the real coroot ray and `2 * Complex.I` on the compact ray. -/
def wallNumerator [Fintype W] (ν : H →ₗ[ℂ] ℂ) (a : W → ℂ) (u : ℂ) (p : Z × ℝ) : ℂ :=
  ∑ w : W, a w * Complex.exp (R.sliceWallWeight α (w.val ν) p.1 +
    u * (R.sliceSplitRate (w.val ν) P.splitNormal * p.2 : ℝ))

set_option maxHeartbeats 1200000 in
private theorem scaled_wallNumerator [Fintype W] (ν : H →ₗ[ℂ] ℂ) (a : W → ℂ)
    (c : ℂ) {u : ℂ} (hu : u ≠ 0) :
    (fun p => c * P.wallNumerator ν a u p) =
      schmidCartanWallFormula (fun w : W => R.sliceSplitRate (w.val ν) P.splitNormal)
        (fun w => R.sliceWallWeight α (w.val ν)) a (fun _ => c * u) 1 u := by
  funext p
  rw [wallNumerator, schmidCartanWallFormula, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  field_simp

variable [T2Space G] [ConnectedSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
  {X₀ : R.cartanSliceSubalgebra h} {Y₀ : R.cartanSliceSubalgebra 𝔱}

omit [T2Space G] [ConnectedSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem numerator_congr (h₀ : R.zeroGroup = ⊤) (ht : R.IsThetaStableCartan 𝔱)
    (B : SortedWeightBasis (R.cartanSliceSubalgebra 𝔱) Y₀)
    (C : WeightBasis (R.cartanSliceSubalgebra 𝔱)) (b' : R.cartanSubgroup 𝔱)
    {Φ θ : G → ℂ} (heq : EqOn Φ θ R.regularSet) (x : 𝔱) :
    R.cartanSliceDenominator B C b' x * Φ (((b' : R.zeroGroup) : G) * R.cartanSlice 𝔱 x) =
    R.cartanSliceDenominator B C b' x * θ (((b' : R.zeroGroup) : G) * R.cartanSlice 𝔱 x) := by
  by_cases hr : R.weylDiscriminant (((b' : R.zeroGroup) : G) * R.cartanSlice 𝔱 x) = 0
  · have hs := R.cartanSliceDenominator_sq B C b' h₀ ht x
    rw [hr, Complex.ofReal_zero, mul_zero] at hs
    rw [sq_eq_zero_iff.mp hs, zero_mul, zero_mul]
  exact congrArg (_ * ·) (heq hr)

include hh hα hb in
set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2500000 in
/-- Matching for arbitrary smooth expressions for the two local numerators. -/
theorem normal_matching_of_numerators (h₀ : R.zeroGroup = ⊤) (ht : R.IsThetaStableCartan 𝔱)
    (B : SortedWeightBasis H X₀) (C : WeightBasis H)
    (B' : SortedWeightBasis (R.cartanSliceSubalgebra 𝔱) Y₀)
    (C' : WeightBasis (R.cartanSliceSubalgebra 𝔱)) (b' : R.cartanSubgroup 𝔱)
    (hb' : ((b' : R.zeroGroup) : G) = b₀) (y : Z × ℝ → 𝔱)
    (hy : ∀ p, (y p : R.lieAlgebra) = (p.1.val : R.lieAlgebra) + p.2 • P.compactDirection)
    {θ : G → ℂ} (hθ : R.HasRegularCasimirRepresentative θ) (F N : Z × ℝ → ℂ)
    (hF : ContDiff ℝ ∞ F) (hN : ContDiff ℝ ∞ N)
    (hs : ∀ᶠ p in 𝓝 (0 : Z × ℝ), 0 < p.2 →
      R.cartanSliceDenominator B C b (p.1.val + p.2 • P.coroot) *
        θ (b₀ * R.cartanSlice h (p.1.val + p.2 • P.coroot)) = F p)
    (hk : ∀ᶠ p in 𝓝 (0 : Z × ℝ), 0 < p.2 →
      R.cartanSliceDenominator B' C' b' (y p) *
        θ (((b' : R.zeroGroup) : G) * R.cartanSlice 𝔱 (y p)) = N p) :
    ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ ∀ᶠ z in 𝓝 (0 : Z),
      rankOneWallDerivative (fun p => c * F p) z = rankOneWallDerivative (fun p => d * N p) z := by
  obtain ⟨hc, ha, L, Φ, heq, hmatch⟩ := P.hasRankOneRayMatching_of_casimir hh hα hb B hθ
  obtain ⟨μ, hμ, -⟩ := hθ
  have cy : Continuous y := by
    apply _root_.Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
    change Continuous (fun p => (y p : R.lieAlgebra))
    simp_rw [hy]
    exact (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).add
      (continuous_snd.smul continuous_const)
  obtain ⟨c, hc', hpos⟩ := P.eventually_weightedSliceValue_eq_numerator hh hα hb hc ha μ h₀ L Φ
    hh B C b (fun p => p.1.val + p.2 • P.coroot)
    ((continuous_subtype_val.comp continuous_fst).add (continuous_snd.smul continuous_const))
    (fun t => ![0,0,t]) (by apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop)
    (by ext i; fin_cases i <;> simp) (by intro t; simp [abs_of_nonneg (sq_nonneg t)])
    (by intro p; simp [rankOneWallVector, cartanSlice])
  obtain ⟨d, hd, hneg⟩ := P.eventually_weightedSliceValue_eq_numerator hh hα hb hc ha μ h₀ L Φ
    ht B' C' b' y cy (fun t => ![t,-t,0])
    (by apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop)
    (by ext i; fin_cases i <;> simp) (by intro t; simp [← sq, abs_of_nonneg (sq_nonneg t)])
    (by intro p; simp [rankOneWallVector, cartanSlice, hy, hb', compactDirection,
      sub_eq_add_neg])
  refine ⟨c, d, hc', hd, hmatch _ _ (contDiff_const.mul hF) (contDiff_const.mul hN) ?_⟩
  have he : Tendsto (fun p : Z × ℝ => (p.1, Real.sqrt |p.2|)) (𝓝 0) (𝓝 0) := by
    have ht' : Continuous (fun p : Z × ℝ => (p.1, Real.sqrt |p.2|)) :=
      continuous_fst.prodMk continuous_snd.abs.sqrt
    simpa using! ht'.tendsto 0
  filter_upwards [he.eventually hpos, he.eventually hneg, he.eventually hs, he.eventually hk]
    with p hp hn hs' hk' hq
  have hq' := Real.sqrt_pos.mpr (abs_pos.mpr hq)
  by_cases hsign : 0 < p.2
  · simp only [rankOneCartanRay, hsign, ite_true]
    exact (hp hq').trans (congrArg (c * ·) ((numerator_congr h₀ hh B C b heq _).trans (hs' hq')))
  · simp only [rankOneCartanRay, hsign, ite_false]
    exact (hn hq').trans (congrArg (d * ·) ((numerator_congr h₀ ht B' C' b' heq _).trans (hk' hq')))

include hh hα hb in
set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2500000 in
/-- The two Schmid normal derivatives agree up to a single nonzero constant
in a neighborhood in the common wall. -/
theorem sliceWallDerivative_matching [Fintype W] (h₀ : R.zeroGroup = ⊤)
    (ht : R.IsThetaStableCartan 𝔱) (B : SortedWeightBasis H X₀) (C : WeightBasis H)
    (B' : SortedWeightBasis (R.cartanSliceSubalgebra 𝔱) Y₀)
    (C' : WeightBasis (R.cartanSliceSubalgebra 𝔱)) (b' : R.cartanSubgroup 𝔱)
    (hb' : ((b' : R.zeroGroup) : G) = b₀) (y : Z × ℝ → 𝔱)
    (hy : ∀ p, (y p : R.lieAlgebra) = (p.1.val : R.lieAlgebra) + p.2 • P.compactDirection)
    {θ : G → ℂ} (hθ : R.HasRegularCasimirRepresentative θ) (ν : H →ₗ[ℂ] ℂ) (a a' : W → ℂ)
    (hs : ∀ᶠ p in 𝓝 (0 : Z × ℝ), 0 < p.2 →
      R.cartanSliceDenominator B C b (p.1.val + p.2 • P.coroot) *
        θ (b₀ * R.cartanSlice h (p.1.val + p.2 • P.coroot)) = P.wallNumerator ν a 2 p)
    (hk : ∀ᶠ p in 𝓝 (0 : Z × ℝ), 0 < p.2 →
      R.cartanSliceDenominator B' C' b' (y p) *
        θ (((b' : R.zeroGroup) : G) * R.cartanSlice 𝔱 (y p)) = P.wallNumerator ν a' (2 * Complex.I) p) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ᶠ z in 𝓝 (0 : Z),
      R.sliceWallDerivative P ν a z = c * R.sliceWallDerivative P ν a' z := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hi := mul_ne_zero h2 Complex.I_ne_zero
  have smooth (e : W → ℂ) (u : ℂ) (hu : u ≠ 0) : ContDiff ℝ ∞ (P.wallNumerator ν e u) := by
    have Hs := P.scaled_wallNumerator ν e 1 hu
    simp only [one_mul] at Hs
    change ContDiff ℝ ∞ (fun p => P.wallNumerator ν e u p)
    erw [Hs]
    exact contDiff_schmidCartanWallFormula _ _ _ contDiff_const _ _
  obtain ⟨c, d, hc, hd, he⟩ := P.normal_matching_of_numerators hh hα hb h₀ ht B C B' C' b' hb' y hy hθ
    _ _ (smooth a _ h2) (smooth a' _ hi) hs hk
  refine ⟨(d * (2 * Complex.I)) / (c * 2), div_ne_zero (mul_ne_zero hd hi) (mul_ne_zero hc h2), ?_⟩
  refine he.mono fun z hz => ?_
  erw [P.scaled_wallNumerator ν a c h2, P.scaled_wallNumerator ν a' d hi,
    rankOneWallDerivative_schmidCartanWallFormula _ _ _ contDiff_const _ h2,
    rankOneWallDerivative_schmidCartanWallFormula _ _ _ contDiff_const _ hi] at hz
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hc h2), mul_comm]
  exact hz


end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
