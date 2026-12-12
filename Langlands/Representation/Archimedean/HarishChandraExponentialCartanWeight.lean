import Langlands.Algebra.AdjointCartanDiscriminant
import Langlands.Representation.Archimedean.HarishChandraCartanDenominatorEigen
import Langlands.Representation.Archimedean.HarishChandraExponentialSliceDiscriminant
import Langlands.Representation.Archimedean.HarishChandraExponentialSliceWeighted
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter LieAlgebra Module NormedSpace
open scoped ContDiff Manifold Topology

namespace Langlands.Archimedean

open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Geometry.Manifold
open Langlands.LinearAlgebra Langlands.LinearAlgebra.WeylCharacter

open private eventuallyEq_const_mul_ofReal_sqrt_abs from
  Langlands.Representation.Archimedean.RealAdjointCartanWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]
  [I.Boundaryless] [T2Space G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "F(" a ")" => realAdjointFixedSubalgebra I a
private abbrev cartanFixedModule (a : G) : Submodule ℝ E := (realAdjointFixedSubalgebra I a).toSubmodule
local notation "Fixed(" a ")" => cartanFixedModule I a
local notation "D(" a ")" => conjugationDifference I a
local notation "Orbit(" a ")" => LinearMap.range (D(a))
local notation "Params(" a ")" => Orbit(a) × Fixed(a)

variable (a : G) (s : realAdjointFixedSubalgebra I a)

local notation "Z" => adjointCentralizer (K := ℝ) s

private local instance (priority := 1100) : NormedAddCommGroup Z := realLieAlgebraNorm Z
private local instance (priority := 1100) : NormedSpace ℝ Z := realLieAlgebraNormedSpace Z
private local instance : MetricSpace Z := (realLieAlgebraNorm Z).toMetricSpace
private local instance : UniformSpace Z := (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace
private local instance : TopologicalSpace Z :=
  (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace.toTopologicalSpace

/-- Multiply the slice half-density on the centralizer of the parameter by
    the square root of the transverse Lie algebra determinant. -/
def exponentialCartanWeightedHalfDensity (L : Params(a) ≃L[ℝ] E) (x : Z) : ℝ :=
  adjointTransverseWeight s x * fixedExponentialSliceHalfDensity I a L (x : F(a))

variable {C : LieSubalgebra ℝ (GroupLieAlgebra I G)}
  [C.complexification.IsCartanSubalgebra] [(derivedCartan C.complexification).IsCartanSubalgebra]
  [IsKilling ℂ (ComplexGroupLieAlgebra I G ⧸ center ℂ (ComplexGroupLieAlgebra I G))]
  [IsKilling ℂ (derivedSeries ℂ (ComplexGroupLieAlgebra I G) 1)]

local notation "J" => derivedCartan C.complexification
local notation "P" => IsKilling.rootSystem (J)

set_option maxHeartbeats 1500000 in
/-- On the invertible transverse locus of a common Cartan, the product of
    the Lie algebra square-root weight and the chart half-density is locally
    a nonzero constant multiple of the group denominator. -/
theorem eventuallyEq_exponentialCartanWeightedHalfDensity_cartanDenominator
    [IsLieAbelian (adjointCentralizer (K := ℝ) s)]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (ha : IsCompl Orbit(a) (LinearMap.ker (D(a)))) (L : Params(a) ≃L[ℝ] E)
    (hs : (ad ℝ (F(a)) s).IsSemisimple)
    (hC : C ≤ F(a)) (e : Z ≃ₗ[ℝ] C)
    (he : ∀ y, (e y : 𝔤) = ((y : F(a)) : 𝔤))
    (hR : CartanRootDecomposition C.complexification) (c : CartanWeightBasis C.complexification ι)
    (hD : CartanRootDecomposition (J)) (d : CartanWeightBasis (J) κ) (b : (P).Base)
    (x : Z) (hx : adjointTransverseDeterminant s x ≠ 0)
    (hσx : 0 < fixedExponentialSliceDensity I a L (0, (x : F(a)))) :
    ∃ c₀ : ℂ, c₀ ≠ 0 ∧
      (fun y => (exponentialCartanWeightedHalfDensity I a s L y : ℂ)) =ᶠ[𝓝 x]
        fun y => c₀ * cartanExponentialWeylDenominator I a e.toLinearMap d b y := by
  let k := finrank ℝ Z
  let f (y : Z) : ℝ :=
    (shiftedAdjointCharpoly I (translatedCentralizerExponential I a (y : F(a)))).coeff k
  let σ (y : Z) := fixedExponentialSliceDensity I a L (0, (y : F(a)))
  let M := fixedExponentialSliceBlockEquiv I a ha
  let cL := |(L.symm.toContinuousLinearMap.comp M.toContinuousLinearMap).det|
  let p := cartanExponentialWeylDenominator I (C := C) a e.toLinearMap d b
  let ε : ℂ := (-1 : ℂ) ^ (posRoots (crystallographicWeightDatumBase (P) b)).card
  have hcL : 0 < cL := by
    have hn := (M.trans L.symm).toLinearEquiv.isUnit_det'.ne_zero
    exact abs_pos.mpr hn
  have hratio (y : Z) (hy : adjointTransverseDeterminant s y ≠ 0) :
      cL * |f y| = σ y * |adjointTransverseDeterminant s y| := by
    have hyU : IsUnit (adjointCentralizerTransverseAction s y) :=
      (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hy)
    obtain ⟨hker, hrange⟩ := adjoint_ker_range_eq_of_isUnit_transverse hs y hyU
    have hyS : IsCompl (LinearMap.ker (ad ℝ (F(a)) (y : F(a))))
        (LinearMap.range (ad ℝ (F(a)) (y : F(a)))) := by
      rw [hker, hrange]
      exact isCompl_adjointCentralizer_range hs
    have hdim : finrank ℝ (LinearMap.ker (ad ℝ (F(a)) (y : F(a)))) = k :=
      congrArg (fun U : Submodule ℝ (F(a)) => finrank ℝ U) hker
    have hLie : |adjointCentralizerCharpolyCoeff y| = |adjointTransverseDeterminant s y| := by
      rw [adjointCentralizerCharpolyCoeff_eq_sign_det hs, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul]
      rfl
    have h := abs_shiftedAdjointCharpoly_coeff_translatedCentralizerExponential_normalized
      I a ha L (y : F(a)) hyS
    have hh : cL * |f y| = σ y * |adjointCentralizerCharpolyCoeff y| := by
      dsimp only at h
      rw [hdim] at h
      exact h
    exact hh.trans (congrArg (fun t : ℝ => σ y * t) hLie)
  have hfx : f x ≠ 0 := by
    intro h
    have heq := hratio x hx
    rw [h, abs_zero, mul_zero] at heq
    exact (mul_pos hσx (abs_pos.mpr hx)).ne' heq.symm
  have he2 : ε * ε = 1 := by
    dsimp only [ε]
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have hdimC : finrank ℂ C.complexification = k :=
    C.finrank_complexification.trans e.finrank_eq.symm
  have hp2 (y : Z) : (f y : ℂ) = ε * p y ^ 2 := by
    have hsquare := cartanExponentialWeylDenominator_sq I (C := C) a hC e.toLinearMap hR c hD d b y
    have hgroup : a * boundarylessExponential (G := G) I (e.toLinearMap y : 𝔤) =
        translatedCentralizerExponential I a (y : F(a)) :=
      congrArg (fun z : 𝔤 => a * boundarylessExponential (G := G) I z) (he y)
    have hsq : p y ^ 2 = ε * (f y : ℂ) := by
      rw [hgroup, hdimC] at hsquare
      exact hsquare
    rw [hsq, ← mul_assoc, he2, one_mul]
  have hfcont : Continuous f := by
    let j : Z →L[ℝ] E := ((F(a)).incl.toLinearMap.comp (Z).incl.toLinearMap).toContinuousLinearMap
    have h : ContMDiff 𝓘(ℝ, Z) I ∞ (fun y : Z => a * boundarylessExponential I (j y)) :=
      contMDiff_const.mul ((contMDiff_boundarylessExponential (G := G) I).comp j.contDiff.contMDiff)
    exact (continuous_shiftedAdjointCharpoly_coeff I k).comp h.continuous
  have hpcont : Continuous p :=
    (contDiff_cartanExponentialWeylDenominator I a e.toLinearMap d b).continuous
  obtain ⟨c₁, hc₁, hsqrt⟩ := eventuallyEq_const_mul_ofReal_sqrt_abs
    hfcont.continuousAt hpcont.continuousAt hfx (Eventually.of_forall hp2)
  have hinv : ∀ᶠ y : Z in 𝓝 x, adjointTransverseDeterminant s y ≠ 0 :=
    (contDiff_adjointTransverseDeterminant s).continuous.continuousAt.eventually_ne hx
  refine ⟨(Real.sqrt cL : ℂ) * c₁, mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr hcL).ne') hc₁, ?_⟩
  filter_upwards [hinv, hsqrt] with y hy hsy
  have hw : exponentialCartanWeightedHalfDensity I a s L y =
      Real.sqrt cL * Real.sqrt |f y| := by
    change Real.sqrt |adjointTransverseDeterminant s y| * Real.sqrt (σ y) = _
    rw [← Real.sqrt_mul (abs_nonneg _), mul_comm |adjointTransverseDeterminant s y| (σ y),
      ← hratio y hy, Real.sqrt_mul hcL.le]
  change (exponentialCartanWeightedHalfDensity I a s L y : ℂ) = _
  rw [hw, Complex.ofReal_mul, hsy, mul_assoc]

end Langlands.Archimedean
