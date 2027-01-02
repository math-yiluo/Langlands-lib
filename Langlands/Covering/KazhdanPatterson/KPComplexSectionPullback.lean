import Langlands.Covering.KazhdanPatterson.KPSectionDegreeOne
import Langlands.Covering.KazhdanPatterson.KPTraceArchProduct
import Langlands.Stabilization.Coefficient.EvenGLFixedProof

/-! # Matching complex power pullbacks on the split centre -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 360000
namespace Langlands.KazhdanPatterson
open KTheory NumberField BaseChange TraceFormula QuotientIntegration JacquetLanglands Global ArchimedeanGL
open Langlands.GeneralLinear Covering.GenuineAutomorphic
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open NormalizedTwoCocycle.Extension (sectionMap inl)
open scoped NNReal Classical Matrix.Norms.Operator CompactlySupported
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
open KPArchRadial KPArchRadial.ComplexPlace

variable {r n : ℕ}
local notation "G" => Langlands.GeneralLinear r ℂ

/-- The ratio of the square roots of the complex absolute values of the
Weyl discriminants. Its denominator is nonzero at regular powers. -/
def kpComplexWeylRatio (n : ℕ) (y : G) : ℂ :=
  (‖weylDiscriminant (y ^ n)‖ : ℂ) / (‖weylDiscriminant y‖ : ℂ)

theorem kpComplexWeylRatio_conj_scalar (a : ℂˣ) (u y : G) :
    kpComplexWeylRatio n (scalar a * (u⁻¹ * y * u)) = kpComplexWeylRatio n y := by
  have hc : Commute (scalar a) (u⁻¹ * y * u) :=
    (Subgroup.mem_center_iff.mp (scalarToCenter a).property _).symm
  have he (v : G) : weylDiscriminant (u⁻¹ * v * u) = weylDiscriminant v := by
    simpa only [inv_inv] using weylDiscriminant_conj u⁻¹ v
  have hp : (u⁻¹ * y * u) ^ n = u⁻¹ * y ^ n * u := by
    simpa only [inv_inv] using _root_.conj_pow (a := u⁻¹) (b := y) (i := n)
  rw [kpComplexWeylRatio, hc.mul_pow, ← map_pow, weylDiscriminant_scalar_mul,
    weylDiscriminant_scalar_mul, hp, he, he, kpComplexWeylRatio]

theorem kpComplexWeylRatio_mul (y : G) (hy : IsRegularSemisimple (y ^ n)) :
    (‖weylDiscriminant y‖ : ℂ) * kpComplexWeylRatio n y = ‖weylDiscriminant (y ^ n)‖ := by
  have h := det_ordinaryWeylDifferential _ (kpRegular_of_regular_pow hy)
  have hn : weylDiscriminant y ≠ 0 := h.2 ▸ h.1.ne_zero
  rw [kpComplexWeylRatio, mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hn)]

section Local
variable {K : Type} [Field K] [NumberField K] [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ r c)
  {v : NumberField.InfinitePlace K} (hv : v.IsComplex)
local notation "w" => (Sum.inr v : KTheory.NumberFieldPlace K)
local notation "L" => Langlands.GeneralLinear r (KTheory.placeCompletion K w)
local notation "B" => baseChange K (KTheory.placeCompletion K w) r
local notation "S" => C.datum.localCocycle w
local notation "e" => linearModel hv r
local notation "s" => kpSectionScalar r w

/-- Matching on every split translate, for an arbitrary function on the complex group. -/
theorem kpComplexWeylRatio_match (f : G → ℂ) (x : Langlands.GeneralLinear r K)
    (hx : IsRegularSemisimple (x ^ n)) (t : ℝ≥0ˣ) :
    kpTracePlaceMatch C.datum w x (kpTraceStarCoordinate C x w 1)
      (kpSectionLinearSlice w t (fun y => kpComplexWeylRatio n (e y) * f (e y ^ n)))
      (kpSectionCoverSlice C w t (coverTest hv C f)) := by
  have hc (y : G) : Commute (e (s t)) y := by
    obtain ⟨z,rfl⟩ := (e).surjective y
    have hs := kpSectionScalar_mem_center r w t
    exact (show Commute (s t) z from (Subgroup.mem_center_iff.mp hs z).symm).map (e)
  obtain ⟨a,ha⟩ : ∃ a : ℂˣ, scalar a = e (s t) := by
    have h : e (s t) ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun y => (hc y).symm.eq
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at h
    exact h
  have hcov : kpSectionCoverSlice C w t (coverTest hv C f) =
      coverTest hv C (fun y => f (e (s t) ^ n * y)) := by
    funext y
    have hp : ComplexPlace.project hv C (sectionMap S (s t)) = e (s t) := rfl
    rw [kpSectionCoverSlice, kpNthPowerLift, coverTest, coverTest, map_mul, phase_power,
      one_mul, map_mul, map_pow, hp]
  intro ν _ _
  rw [weyl_linearModel hv r, weyl_linearModel hv r, map_pow, map_pow, hcov, coverIntegral_eq,
    orbitalIntegral, twistedOrbitalIntegral, orbitalIntegral, twistedOrbitalIntegral,
    ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  induction z using Quotient.inductionOn with
  | h y =>
    rw [twistedOrbitFunction_mk, twistedOrbitFunction_mk, kpSectionLinearSlice,
      map_mul (e) (s t), (hc _).mul_pow, ← mul_assoc]
    congr 1
    rw [← ha, MonoidHom.id_apply, map_mul, map_mul, map_inv, kpComplexWeylRatio_conj_scalar]
    exact kpComplexWeylRatio_mul _ (regular_linearModel hv x hx)
end Local

section Tensor
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
local notation "I" => NumberField.InfinitePlace K
local notation "hv" => IsTotallyComplex.isComplex
local notation "A" => InfiniteAdelicGL K (r+1)
local notation "T" => SmoothCompactKernel K (r+1)
local notation "ev" => infiniteCoordinates K (r+1)
local notation "H" => Langlands.GeneralLinear (r+1) ℂ

/-- Product of local Weyl ratios times the test evaluated at the power. -/
def kpComplexSectionPullback (n : ℕ) (g : T) (x : A) : ℂ :=
  (∏ v : I, kpComplexWeylRatio n (linearModel (hv v) (r+1) (ev x v))) * g.val.val (x ^ n)

namespace KPTraceCoverData
variable [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ (r+1) c) (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
local notation "D" => C.datum
local notation "B" => fun i => NormalizedTwoCocycle.Extension ((D).localCocycle i)
local notation "L" => fun v : I => GeneralLinear (r+1) (placeCompletion K (.inr v))

/-- Both sections are continuous lifts with the same value at the identity. -/
theorem traceInfiniteMap_eq_archProductSection : C.traceInfiniteMap hr h1 = C.archProductSection := by
  let := C.topology
  have := C.group
  let := (D).adelicTopology
  have : ConnectedSpace H := Langlands.Stabilization.Coefficient.connectedSpace_GL
  have (v : I) : ConnectedSpace ((L) v) := (linearModel (hv v) (r+1)).toHomeomorph.connectedSpace_iff.mpr inferInstance
  have : ConnectedSpace A := (ev).toHomeomorph.connectedSpace_iff.mpr inferInstance
  have hp := kpNumberFieldAdelicProjection_isCoveringMap D C.levels C.proj
  apply DFunLike.coe_injective
  refine hp.eq_of_comp_eq (C.continuous_traceInfiniteMap hr h1) C.continuous_archProductSection
    (funext fun x => ?_) 1 (by rw [map_one, map_one])
  exact (C.projection_traceInfiniteMap hr h1 x).trans (C.projection_archProductSection x).symm

/-- The trace section evaluates a tensor as the product of the values on the
complex local splittings. -/
theorem complex_archTensor (u : ∀ v : I, (B) (.inr v) → ℂ)
    (hu : ∀ v a y, u v (inl ((D).localCocycle (.inr v)) a * y) = (C.ε.val⁻¹ a : ℂ) * u v y)
    (x : A) : kpArchTensor D C.ε.val⁻¹ u (C.traceArchLift hr h1 x) =
      ∏ v, u v (C.archTestLift v (ev x v)) := by
  have he : C.traceArchLift hr h1 x =
      kpArchAssembly D (fun v => C.archTestLift v (ev x v)) := by
    apply Subtype.ext
    change C.traceInfiniteMap hr h1 x = C.archProductSection x
    rw [C.traceInfiniteMap_eq_archProductSection]
  rw [he, kpArchTensor_assembly D _ _ hu]

/-- Whenever the power pullback is a smooth compact kernel, it is a matching
ordinary kernel for the given pure test. -/
theorem complex_sectionKernelPair {j g : T} (hg : KPArchPureKernel g)
    (hj : j.val.val = kpComplexSectionPullback n g) : C.SectionKernelPair hr h1 j g := by
  obtain ⟨f,hf⟩ := hg
  let e := fun v : I => linearModel (hv v) (r+1)
  let F := fun (v : I) (y : H) => f v ((e v).symm y)
  let a : ∀ w : KTheory.NumberFieldPlace K, GeneralLinear (r+1) (placeCompletion K w) → ℂ
    | .inl _ => fun _ => 0
    | .inr v => fun y => kpComplexWeylRatio n (e v y) * F v (e v y ^ n)
  let b : ∀ w, (B) w → ℂ
    | .inl _ => fun _ => 0
    | .inr v => coverTest (hv v) C (F v)
  have hb (v : I) (z : rootsOfUnity n K) (y : (B) (.inr v)) :
      b (.inr v) (inl ((D).localCocycle (.inr v)) z * y) = (C.ε.val⁻¹ z : ℂ) * b (.inr v) y :=
    coverTest_anti (hv v) C (F v) z y
  refine ⟨a, b, fun x hx t v => kpComplexWeylRatio_match C (hv v) (F v) x hx t, hb,
    fun x => ?_, fun x => ?_⟩
  · rw [hj, kpComplexSectionPullback, hf, kpSectionArchFamily_prod f, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    change _ * f v (Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval v) (x ^ n)) =
      _ * f v ((e v).symm (e v (ev x v) ^ n))
    rw [map_pow, ← map_pow (e v), ContinuousMulEquiv.symm_apply_apply]
    rfl
  · rw [C.complex_archTensor hr h1 _ hb, hf, kpSectionArchFamily_prod f]
    refine Finset.prod_congr rfl fun v _ => ?_
    change f v (ev x v) = coverTest (hv v) C (F v) (C.archTestLift v (ev x v))
    rw [C.coverTest_archTestLift]
    exact congrArg (f v) ((e v).symm_apply_apply _).symm

end KPTraceCoverData
end Tensor
end Langlands.KazhdanPatterson
