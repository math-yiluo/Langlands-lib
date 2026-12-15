import Langlands.Covering.KazhdanPatterson.KPArchRegularOrbit

/-! # Joint orbital matching at the infinite places -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
open scoped Classical
namespace Langlands.KazhdanPatterson.KPArchRadial
open BaseChange JacquetLanglands TraceFormula QuotientIntegration KTheory NumberField
open _root_.MeasureTheory _root_.MeasureTheory.Measure
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} {C : KPTraceCoverData hζ 2 c} {he : Even n}
  (x : GeneralLinear 2 K)
local notation "I" => NumberField.InfinitePlace K
local notation "L" => fun v : I => GeneralLinear 2 (placeCompletion K (.inr v))
local notation "B" => fun v : I => baseChange K (placeCompletion K (.inr v)) 2 x
local notation "Q" => fun v : I => LeftQuotient (glCentralizer ((B) v))
local notation "A" => rootsOfUnity n K

/-- Compact continuous tests with spherical slices at all infinite places. -/
def IsJointSphericalTest (f : (∀ v : I, (L) v) → ℂ) : Prop :=
  Continuous f ∧ HasCompactSupport f ∧ ∀ v a, IsSphericalTest v (fun y => f (Function.update a v y))

variable (C) in
/-- Assemble the local corrected orbits using a single family of coefficients. -/
def jointStarOrbit (a : NumberFieldPlace K → A) (q : ∀ v : I, (Q) v) :
    kpPureArchimedeanSubgroup C.datum :=
  kpArchAssembly C.datum (fun v => starOrbit C x v (a (.inr v)) (q v))

private theorem slice_match (hx : IsRegularSemisimple (x ^ n)) (v : I)
    (T : MatchingOperator v C he) (μ : Measure ((Q) v)) (hr : μ.Regular)
    (hi : ∀ g, MeasurePreserving (rightTranslate _ g) μ μ)
    {f : (L) v → ℂ} (hf : IsSphericalTest v f) :
    let a := kpRankTwoTraceSigns he x (kpTrace_ne_zero_of_regular_even he x hx) (.inr v)
    (∫ q, (kpTracePlaceWeyl x (.inr v) : ℂ) * f (linearOrbit x v q) ∂μ) =
      ∫ q, ((kpTracePlaceWeyl (x ^ n) (.inr v) : ℂ) * T.weight (starOrbit C x v a q)) *
        f (T.point (linearOrbit x v q ^ n)) ∂μ := by
  have hl : orbitalIntegral ((B) v) μ f = ∫ q, f (linearOrbit x v q) ∂μ := by
    apply integral_congr_ae
    filter_upwards with q
    induction q using Quotient.inductionOn with
    | h g => rfl
  have hm := T.match_test f hf x hx μ hr hi
  rw [hl, coverOrbitalIntegral] at hm
  dsimp only
  rw [integral_const_mul, hm, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  rw [← starOrbit_out, starOrbit_right, mul_assoc]

/-- The joint comparison uses the same star family as the local tests. Both orbital
integrals are absolutely convergent before multiplication by Weyl factors. -/
theorem jointTransfer_orbital (T : ∀ v : I, MatchingOperator v C he)
    {f : (∀ v : I, (L) v) → ℂ} (hf : IsJointSphericalTest f) (hx : IsRegularSemisimple (x ^ n))
    (μ : ∀ v : I, Measure ((Q) v)) (hr : ∀ v, (μ v).Regular)
    (hi : ∀ v g, MeasurePreserving (rightTranslate _ g) (μ v) (μ v)) :
    let a := kpRankTwoTraceSigns he x (kpTrace_ne_zero_of_regular_even he x hx)
    let F := fun q : ∀ v : I, (Q) v => f fun v => linearOrbit x v (q v)
    let U := fun q => jointTransfer T f (jointStarOrbit C x a q)
    kpTraceStarFamily C x a ∧ Integrable F (Measure.pi μ) ∧ Integrable U (Measure.pi μ) ∧
      (∏ v : I, (kpTracePlaceWeyl x (.inr v) : ℂ)) * (∫ q, F q ∂Measure.pi μ) =
      (∏ v : I, (kpTracePlaceWeyl (x ^ n) (.inr v) : ℂ)) * ∫ q, U q ∂Measure.pi μ := by
  let := C.topology
  have ht : ∀ v : I, T2Space ((Q) v) := fun v => (orbitQuotient_topology x v).1
  have hc : ∀ v : I, SecondCountableTopology ((Q) v) := fun v => (orbitQuotient_topology x v).2.1
  have hs : ∀ v : I, SigmaCompactSpace ((Q) v) := fun v => (orbitQuotient_topology x v).2.2
  have hm : ∀ v, (μ v).Regular := hr
  have hn : ∀ v : I, Nonempty ((Q) v) := fun v => ⟨leftQuotientMap _ 1⟩
  let a := kpRankTwoTraceSigns he x (kpTrace_ne_zero_of_regular_even he x hx)
  let p := linearOrbit x
  let d (v : I) := (T v).point ∘ (fun q => p v q ^ n)
  let u (v : I) := (T v).weight ∘ starOrbit C x v (a (.inr v))
  let w (v : I) := (kpTracePlaceWeyl x (.inr v) : ℂ)
  let z (v : I) := (kpTracePlaceWeyl (x ^ n) (.inr v) : ℂ)
  have hp (v : I) : IsProperMap (p v) := (proper_linearOrbit x v hx).1
  have hd (v : I) : IsProperMap (d v) := (T v).proper.comp (proper_linearOrbit x v hx).2
  have hu (v : I) : Continuous (u v) := (T v).continuous.comp (continuous_starOrbit C x v _ hx)
  have hU (q : ∀ v : I, (Q) v) : jointTransfer T f (jointStarOrbit C x a q) = weightedEval d u f q := by
    simp only [jointStarOrbit, jointTransfer_assembly, starOrbit_right]
    rfl
  refine ⟨kpRankTwoTraceSigns_starFamily C he x hx _, ?_, ?_, ?_⟩
  · apply (integrable_weightedEval μ hp (w := fun _ _ => 1) (fun _ => continuous_const) hf.1 hf.2.1).congr
    filter_upwards with q
    simp [weightedEval, p]
  · exact (integrable_weightedEval μ hd hu hf.1 hf.2.1).congr (ae_of_all _ fun q => (hU q).symm)
  · have h := integral_weightedEval_eq μ hp hd (w := fun v _ => w v)
      (u := fun v q => z v * u v q) (fun _ => continuous_const)
      (fun v => continuous_const.mul (hu v)) hf.1 hf.2.1
      (fun v y => slice_match x hx v (T v) (μ v) (hr v) (hi v) (hf.2.2 v y))
    simp only [weightedEval, Finset.prod_mul_distrib, mul_assoc, integral_const_mul] at h
    refine h.trans (congrArg (fun t => (∏ v, z v) * t) (integral_congr_ae ?_))
    exact ae_of_all _ fun q => (hU q).symm

end Langlands.KazhdanPatterson.KPArchRadial
