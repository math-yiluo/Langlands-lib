import Langlands.Covering.KazhdanPatterson.KPJointSplitAverage
import Langlands.Covering.KazhdanPatterson.KPJointScalarTest

/-! # Spherical translates and matching of normalized scalar values -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
namespace Langlands.KazhdanPatterson
open Global KTheory BaseChange KPArchRadial GeneralLinear _root_.MeasureTheory
open private positiveUnitRoot from Langlands.Covering.KazhdanPatterson.KPSplitCentreQuotientGeometry
open scoped NNReal Classical
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K]
local notation "I" => NumberField.InfinitePlace K
local notation "L" => fun v : I => GeneralLinear 2 (placeCompletion K (.inr v))

namespace KPArchRadial

theorem splitScalar_commute (v : I) (t : ℝ≥0ˣ) (g : (L) v) : Commute (splitScalar v t) g := by
  let b := PositiveRealIdeles.full K (positiveUnitRoot (Module.finrank ℚ K * 2) t)
  change Commute (Matrix.GeneralLinearGroup.map (kpAdeleEval (.inr v))
    (Matrix.GeneralLinearGroup.scalar (Fin 2) b)) g
  rw [Matrix.GeneralLinearGroup.map_scalar]
  exact Matrix.GeneralLinearGroup.scalar_commute _ _

private theorem biUnitary_translate {v : I} {𝕜 : Type} [RCLike 𝕜]
    {e : (L) v ≃ₜ* GeneralLinear 2 𝕜} {f : (L) v → ℂ} (hf : BiUnitaryIn e f) (t : ℝ≥0ˣ) :
    BiUnitaryIn e (fun g => f (splitScalar v t * g)) := by
  intro k l g
  have h := hf k l (e (splitScalar v t) * g)
  simp only [map_mul, ContinuousMulEquiv.symm_apply_apply] at h ⊢
  rw [← mul_assoc, ← mul_assoc, (splitScalar_commute v t _).eq]
  simpa only [mul_assoc] using h

theorem IsSphericalTest.splitTranslate {v : I} {f : (L) v → ℂ} (hf : IsSphericalTest v f) (t : ℝ≥0ˣ) :
    IsSphericalTest v (fun g => f (splitScalar v t * g)) :=
  ⟨hf.1.comp (continuous_const.mul continuous_id), hf.2.1.comp_homeomorph (Homeomorph.mulLeft _),
    fun hv => biUnitary_translate (hf.2.2.1 hv) t, fun hv => biUnitary_translate (hf.2.2.2 hv) t⟩

theorem IsJointSphericalTest.splitTranslate {a : (∀ v : I, (L) v) → ℂ} (ha : IsJointSphericalTest a)
    (t : ℝ≥0ˣ) : IsJointSphericalTest (KPArchRadial.splitTranslate a t) := by
  let z := fun v : I => splitScalar v t
  refine ⟨ha.1.comp (continuous_const.mul continuous_id),
    ha.2.1.comp_homeomorph (Homeomorph.mulLeft z), ?_⟩
  intro v b
  have heq : (fun y => KPArchRadial.splitTranslate a t (Function.update b v y)) =
      fun y => a (Function.update (z * b) v (splitScalar v t * y)) := by
    funext y
    apply congrArg a
    funext w
    by_cases h : w = v
    · subst w; simp only [Function.update_self]
    · simp only [Function.update_of_ne h, Pi.mul_apply, z]
  rw [heq]
  exact (ha.2.2 v (z * b)).splitTranslate t

end KPArchRadial

variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {C : KPTraceCoverData hζ 2 0}
  {he : Even n} [MeasurableSpace ℝ≥0ˣ] (α : Measure ℝ≥0ˣ)
local notation "X" => GeneralLinear 2 K
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift C.datum)
local notation "R" => kpTraceNormOneEmbedding K 2
local notation "M" => C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum
local notation "H" => AdelicGL.determinantNormOne K 2
local notation "d" => kpTraceCoverSplit C.datum C.levels C.proj (by decide : (2 : ℕ) ≠ 0)
  (fun b => Subtype.ext b.property)

/-- A pair of quotient tests from a common spherical source by normalized split integration. -/
def kpJointSplitPair (T : ∀ v : I, MatchingOperator v C he) (a : (∀ v : I, (L) v) → ℂ)
    (f : ∀ v : FinitePlace K, GeneralLinear 2 (placeCompletion K (.inl v)) → ℂ)
    (u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ)
    (F : H → ℂ) (U : M → ℂ) : Prop :=
  IsJointSphericalTest a ∧ kpJointFiniteData C f u ∧
    F = kpJointLinearTest (kpJointSplitSource α a) f ∧ U = kpJointCoverTest T (kpJointSplitSource α a) u

variable {T : ∀ v : NumberField.InfinitePlace K, MatchingOperator v C he}
  {a : (∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (placeCompletion K (.inr v))) → ℂ}
  {f : ∀ v : FinitePlace K, GeneralLinear 2 (placeCompletion K (.inl v)) → ℂ}
  {u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ}

theorem kpJointFiniteData.splitPair [BorelSpace ℝ≥0ˣ] [α.IsHaarMeasure]
    (h : kpJointFiniteData C f u) (ha : IsJointSphericalTest a) (hT : ∀ v, MatchesSplitScalar (T v)) :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    kpJointSplitPair α T a f u
      (kpTraceNormalizedSplit (kpTraceNormSplit (by decide : (2 : ℕ) ≠ 0)).symm α 1 (kpJointFullLinearTest a f))
      (kpTraceNormalizedSplit d α n (kpJointFullCoverTest T a u)) :=
  ⟨ha,h,kpJointFullLinearTest_normalized α a f,h.fullCoverTest_normalized α a hT⟩

variable {α} in
theorem kpJointSplitPair.scalar_value {F : H → ℂ} {U : M → ℂ} (h : kpJointSplitPair α T a f u F U)
    (hs : kpJointFiniteSchwartz C f u) (V : Finset (FinitePlace K))
    (hv : ∀ v : {v // v ∉ V}, (Sum.inl v.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    (hc : ∀ v, MatchesCenter (T v)) (b : Kˣ) :
    U (q (C.rationalLift ((scalar b : X) ^ n))) = F (R (scalar b)) := by
  obtain ⟨ha,hf,rfl,rfl⟩ := h
  rw [kpJointCoverTest_splitSource, kpJointLinearTest_splitSource]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => hf.scalar_value hs V hv T hc
    (ha.splitTranslate t) b)

end Langlands.KazhdanPatterson
