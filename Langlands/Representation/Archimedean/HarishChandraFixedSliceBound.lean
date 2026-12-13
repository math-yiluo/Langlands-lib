import Langlands.Algebra.ReductiveNormalSpace
import Langlands.Algebra.ComplexifiedNestedCartan
import Langlands.Algebra.LieCentralRadicalBaseChange
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Langlands.Algebra.NestedAdjointEngel
import Langlands.Representation.Archimedean.HarishChandraFixedRegularDensity
import Langlands.Representation.Archimedean.HarishChandraExponentialSliceDiscriminant

/-! # The discriminant bound in exponential slice coordinates -/

noncomputable section

open Filter Function LieAlgebra Module MeasureTheory Set TopologicalSpace
open scoped TensorProduct ContDiff Distributions Manifold Topology
open Langlands.Algebra Langlands.Analysis Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

section Lie

attribute [local instance 50] realLieAlgebraNorm realLieAlgebraNormedSpace
attribute [local instance] LieRing.ofAssociativeRing

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- A real regular element stays regular after complexification. -/
theorem isRegular_complexification_of_real {x : L} (hx : IsRegular ℝ x) :
    IsRegular ℂ ((1 : ℂ) ⊗ₜ[ℝ] x) := by
  have hdeg (z : L) :
      (ad ℂ (ℂ ⊗[ℝ] L) ((1 : ℂ) ⊗ₜ[ℝ] z)).charpoly.natTrailingDegree =
        (ad ℝ L z).charpoly.natTrailingDegree := by
    rw [show ad ℂ (ℂ ⊗[ℝ] L) ((1 : ℂ) ⊗ₜ[ℝ] z) = (ad ℝ L z).baseChange ℂ from
      LieModule.toEnd_baseChange ℝ ℂ L L z, LinearMap.charpoly_baseChange]
    let p := (ad ℝ L z).charpoly
    have hp : p ≠ 0 := (LinearMap.charpoly_monic _).ne_zero
    have hq : p.map (algebraMap ℝ ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff
      (algebraMap ℝ ℂ).injective).mpr hp
    apply le_antisymm <;> apply Polynomial.natTrailingDegree_le_of_ne_zero
    · rw [Polynomial.coeff_map, map_ne_zero_iff _ (algebraMap ℝ ℂ).injective]
      exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp
    · have h := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hq
      rw [Polynomial.coeff_map, map_ne_zero_iff _ (algebraMap ℝ ℂ).injective] at h
      exact h
  obtain ⟨z, hz⟩ := (dense_isRegular_one_tmul (L := L)).nonempty
  have he := (isRegular_iff_natTrailingDegree_charpoly_eq_rank ℂ _).mp hz
  rw [hdeg] at he
  rw [isRegular_iff_natTrailingDegree_charpoly_eq_rank] at hx ⊢
  refine le_antisymm ?_ (rank_le_natTrailingDegree_charpoly_ad ℂ _)
  rw [hdeg, hx, ← he]
  exact rank_le_natTrailingDegree_charpoly_ad ℝ z

private theorem semisimple_regular_real [IsKilling ℝ L] {x : L} (hx : IsRegular ℝ x) :
    (ad ℝ L x).IsSemisimple := by
  let : IsKilling ℂ (ℂ ⊗[ℝ] L) := LieCentralRadical.isKilling_baseChange
  let z := (1 : ℂ) ⊗ₜ[ℝ] x
  let : (LieSubalgebra.engel ℂ z).IsCartanSubalgebra :=
    isCartanSubalgebra_engel_of_isRegular (isRegular_complexification_of_real hx)
  have hs : (ad ℂ (ℂ ⊗[ℝ] L) z).IsSemisimple :=
    IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra (H := LieSubalgebra.engel ℂ z)
      (LieSubalgebra.self_mem_engel ℂ z)
  rw [show ad ℂ (ℂ ⊗[ℝ] L) z = (ad ℝ L x).baseChange ℂ from
    LieModule.toEnd_baseChange ℝ ℂ L L x] at hs
  exact isSemisimple_of_baseChange (ad ℝ L x) hs

local notation "D" => derivedSeries ℝ L 1

/-- At a regular point the adjoint kernel has dimension the rank and splits
off the adjoint range, also in the presence of a center. -/
theorem realAdjointRegular_ker_range (hr : radical ℝ L = center ℝ L) {x : L}
    (hx : IsRegular ℝ x) : IsCompl (ad ℝ L x).ker (ad ℝ L x).range ∧
      finrank ℝ (ad ℝ L x).ker = LieAlgebra.rank ℝ L := by
  let : IsKilling ℝ (L ⧸ center ℝ L) := isKilling_centerQuotient hr
  let : IsKilling ℝ D := isKilling_derived_of_radical_eq_center hr
  let y := derivedPart (K := ℝ) x
  have hy : IsRegular ℝ y := by
    rw [← realAdjointDiscriminant_ne_zero_iff, ← realAdjointDiscriminant_derivedPart,
      realAdjointDiscriminant_ne_zero_iff]
    exact hx
  have hs := semisimple_regular_real hy
  have hk : (ad ℝ L x).ker = centerAdjoinedNormal (ad ℝ D y).ker := by
    ext v
    rw [LinearMap.mem_ker, ad_eq_comp_derivedPart]
    change ((ad ℝ D y (derivedPart v) : D) : L) = 0 ↔ ad ℝ D y (derivedPart v) = 0
    exact ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩
  refine ⟨by rw [hk]; exact (isCompl_range_ad_centerAdjoinedNormal x
    (isCompl_ker_range_of_isSemisimple hs).symm).symm, ?_⟩
  have hd : finrank ℝ (ad ℝ D y).ker = LieAlgebra.rank ℝ D := by
    have he := (isRegular_iff_finrank_engel_eq_rank ℝ y).mp hy
    rw [engel_eq_adjointCentralizer_of_isSemisimple hs] at he
    exact he
  have hL := (centerProdDerivedEquiv (K := ℝ) (L := L)).toLinearEquiv.finrank_eq
  rw [Module.finrank_prod] at hL
  have h := (ad ℝ L x).finrank_range_add_finrank_ker
  rw [finrank_range_ad_eq_derivedPart] at h
  have h' := (ad ℝ D y).finrank_range_add_finrank_ker
  rw [lieRank_eq_center_add_derived]
  unfold y at *
  omega

end Lie

open private isCompl_adjoint_fixed from Langlands.Representation.Archimedean.HarishChandraFixedSliceForm
open private contMDiff_translatedCentralizerExponential from
  Langlands.Representation.Archimedean.HarishChandraExponentialSliceDensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]
  [I.Boundaryless] [T2Space G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
private abbrev boundFixedModule (a : G) : Submodule ℝ E := (realAdjointFixedSubalgebra I a).toSubmodule
local notation "Fixed(" a ")" => boundFixedModule I a
local notation "Orbit(" a ")" => LinearMap.range (conjugationDifference I a)
local notation "Params(" a ")" => Orbit(a) × Fixed(a)

local notation "F(" a ")" => realAdjointFixedSubalgebra I a
local notation "Reg(" a ")" => realAdjointRegularSet (F(a))

/-- A bound near a group element for the density times the square root of
the absolute first nonzero shifted adjoint characteristic coefficient. -/
def HasLocalRegularDiscriminantBound (Θ : G → ℂ) (a : G) : Prop :=
  ∃ M : ℝ, ∀ᶠ g in 𝓝 a, IsHarishChandraRegular I g →
    Real.sqrt |(shiftedAdjointCharpoly I g).coeff (adjointGeneralizedFixedDimension I g)| *
      ‖Θ g‖ ≤ M

/-- Zero extension from regular points of the translated slice, including
the half-density and a constant measure normalization. -/
def fixedSliceRegularDensity (a : G) (L : Params(a) ≃L[ℝ] E) (c : ℂ) (Θ : G → ℂ) : Fixed(a) → ℂ :=
  (show Set Fixed(a) from Reg(a)).indicator fun y =>
    c * fixedExponentialSliceHalfDensity I a L y * Θ (translatedCentralizerExponential I a y)

theorem measurable_fixedSliceRegularDensity [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace G] [BorelSpace G] (a : G) (L : Params(a) ≃L[ℝ] E)
    (c : ℂ) {Θ : G → ℂ} (hΘ : Measurable Θ) : Measurable (fixedSliceRegularDensity I a L c Θ) := by
  have hreg : IsOpen (show Set Fixed(a) from Reg(a)) :=
    (isOpen_realAdjointRegularSet (L := F(a))).preimage (fixedLieAlgebraNormEquiv I a).symm.continuous
  have hρ : Continuous (fixedExponentialSliceDensity I a L) :=
    (contDiff_continuousLinearMap_det.comp (contDiff_const.clm_comp
      (contDiff_rightCoordinateDerivative I (contMDiff_fixedExponentialConjugationSlice I a)))).continuous.abs
  have hδ : Measurable (fixedExponentialSliceHalfDensity I a L) :=
    (Real.continuous_sqrt.comp (hρ.comp (continuous_const.prodMk continuous_id))).measurable
  exact ((measurable_const.mul (Complex.measurable_ofReal.comp hδ)).mul
    (hΘ.comp (contMDiff_translatedCentralizerExponential I a).continuous.measurable)).indicator
      hreg.measurableSet

set_option maxHeartbeats 1300000 in
theorem HasLocalRegularDiscriminantBound.fixedSlice
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (hclass : IsHarishChandraClass (G := G) I) (μ : Measure G) [μ.IsHaarMeasure]
    (a : G) (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a)))
    (L : Params(a) ≃L[ℝ] E) (c : ℂ) {Θ : G → ℂ} (hb : HasLocalRegularDiscriminantBound I Θ a) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 (0 : Fixed(a)), y ∈ Reg(a) →
      ‖fixedSliceRegularDensity I a L c Θ y‖ * Real.sqrt (realAdjointDiscriminant (L := F(a)) y) ≤ C := by
  have hr : radical ℝ (F(a)) = center ℝ (F(a)) := by
    let : IsKilling ℝ (𝔤 ⧸ center ℝ 𝔤) := isKilling_centerQuotient hclass.1
    exact (hasCentralRadical_iff ℝ (F(a))).mp
      (hasCentralRadical_lieEquivFixedSubalgebra (groupTangentConjugationLieEquiv I a)
        (isCompl_adjoint_fixed I a ha))
  let φ : Fixed(a) → G := fun y => translatedCentralizerExponential I a y
  have hφ : Tendsto φ (𝓝 0) (𝓝 a) := by
    have h₀ : φ 0 = a := by
      change a * boundarylessExponential I (0 : E) = a
      rw [boundarylessExponential_zero, mul_one]
    have ht : Tendsto φ (𝓝 0) (𝓝 (φ 0)) :=
      (contMDiff_translatedCentralizerExponential I a).continuous.tendsto (0 : Fixed(a))
    rwa [h₀] at ht
  obtain ⟨M, hM⟩ := hb
  let J := fixedExponentialSliceBlockEquiv I a ha
  let d := |(L.symm.toContinuousLinearMap.comp J.toContinuousLinearMap).det|
  refine ⟨‖c‖ * Real.sqrt d * M, ?_⟩
  have hreg : ∀ᶠ y : Fixed(a) in 𝓝 0, IsHarishChandraRegular I (φ y) ↔ y ∈ Reg(a) :=
    eventually_isHarishChandraRegular_translatedCentralizerExponential_of_harishChandraClass
      I hclass μ a ha
  have hdim : ∀ᶠ y : Fixed(a) in 𝓝 0, adjointGeneralizedFixedDimension I (φ y) =
      finrank ℝ (LieSubalgebra.engel ℝ (show F(a) from y)) :=
    eventually_adjointGeneralizedFixedDimension_translatedCentralizerExponential I a ha
  filter_upwards [hφ.eventually hM, hreg, hdim] with y hy hyreg hydim
  intro h
  have hbound := hy (hyreg.mpr h)
  have h' : IsRegular ℝ (show F(a) from y) := h
  obtain ⟨hcompl, hk⟩ := realAdjointRegular_ker_range hr h'
  rw [hydim, (isRegular_iff_finrank_engel_eq_rank ℝ _).mp h'] at hbound
  have he := abs_shiftedAdjointCharpoly_coeff_translatedCentralizerExponential_normalized I a ha L y hcompl
  dsimp only at he
  rw [hk] at he
  let σ := fixedExponentialSliceDensity I a L (0, y)
  have he' : d * |(shiftedAdjointCharpoly I (φ y)).coeff (LieAlgebra.rank ℝ (F(a)))| =
      σ * realAdjointDiscriminant (L := F(a)) y := he
  have hs : 0 ≤ σ := abs_nonneg _
  rw [fixedSliceRegularDensity, Set.indicator_of_mem h, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, show fixedExponentialSliceHalfDensity I a L y = Real.sqrt σ from rfl,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hmul := mul_le_mul_of_nonneg_left hbound (mul_nonneg (norm_nonneg c) (Real.sqrt_nonneg d))
  have heq := congrArg Real.sqrt he'
  rw [Real.sqrt_mul (show 0 ≤ d from abs_nonneg _), Real.sqrt_mul hs] at heq
  refine le_trans (le_of_eq ?_) hmul
  rw [mul_right_comm _ ‖Θ _‖, mul_assoc ‖c‖, ← heq]
  ring

end Langlands.Archimedean
