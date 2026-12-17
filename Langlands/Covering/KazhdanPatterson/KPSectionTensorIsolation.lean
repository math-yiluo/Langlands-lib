import Langlands.Covering.KazhdanPatterson.KPSectionIsolationCut
import Langlands.Covering.KazhdanPatterson.KPSectionOperatorIsolation
import Langlands.Covering.KazhdanPatterson.KPTraceTensorRemoval
import Langlands.Covering.KazhdanPatterson.KPTraceTensorConvolution

/-! # Simultaneous isolation on the two split averages -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 3500

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Filter Global TraceFormula KTheory BaseChange JacquetLanglands
open kpTraceCentreCoordinates
open GeneralLinear (scalar)
open scoped NNReal Classical
attribute [local instance] trivialCoefficientAction
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩

variable {K : Type} [Field K] [NumberField K] {r n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ r c)
local notation "V" => KTheory.NumberFieldPlace K
local notation "G" => AdelicGL K r
local notation "H" => AdelicGL.determinantNormOne K r
local notation "R" => kpTraceNormOneEmbedding K r
local notation "D" => C.datum
local notation "σ" => C.rationalLift
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "X" => RationalGL K r
local notation "hA" => fun a : rootsOfUnity n K => (show a ^ n = 1 from Subtype.ext a.property)
local notation "E" => kpAdelicGLEval r
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)
local notation "B" => fun w => baseChange K (KTheory.placeCompletion K w) r
local notation "τ" => (D).localCocycle
local notation "Tensors" => ∀ w : V, (L) w → ℂ
local notation "Covers" => ∀ w : V, (τ w).Extension → ℂ

variable (hr : 0 < r) (α : Measure ℝ≥0ˣ)
local notation "F" => kpTraceAdelicLinearTest hr.ne' n α 1
local notation "U" => kpTraceAdelicCoverTest D C.levels C.proj hr.ne' hA α 1
local notation "π" => kpSplitCentreQuotientProjection D hr.ne'

/-- Local scalar invariance descends to the test on the norm-one group. -/
theorem kpSection_linear_scalar {f : Tensors}
    (hf : ∀ (w : V) (a : (KTheory.placeCompletion K w)ˣ), a ^ n = 1 →
      ∀ g, f w (scalar a * g) = f w g) (a : rootsOfUnity n K) (g : H) :
    F f (R (scalar a.val) * g) = F f g := by
  unfold kpTraceAdelicLinearTest kpTraceNormalizedSplit kpTraceSplitAverage
  apply integral_congr_ae (Eventually.of_forall fun t => ?_)
  have he : kpTraceNormSplit hr.ne' (t, R (scalar a.val) * g) =
      AdelicGL.rational K r (scalar a.val) * kpTraceNormSplit hr.ne' (t, g) := by
    rw [show (t, R (scalar a.val) * g) = (1, R (scalar a.val)) * (t, g) by simp,
      map_mul, kpTraceNormSplit_one]
    rfl
  apply congrArg (fun z : ℂ => (1 : ℂ)⁻¹ * z)
  change linearTensor (kpNumberFieldAdelicLinearHomeomorph n r) f (kpTraceNormSplit hr.ne' (t, R (scalar a.val) * g)) = _
  rw [he, linearTensor, linearTensor]
  apply finprod_congr
  intro w
  rw [kpNumberFieldAdelicLinearHomeomorph_symm_apply,
    kpNumberFieldAdelicLinearHomeomorph_symm_apply, map_mul, kpAdelicGLEval_rational]
  unfold scalar
  rw [Matrix.GeneralLinearGroup.map_scalar]
  apply hf
  rw [← map_pow, (mem_rootsOfUnity ..).mp a.property, map_one]

/-- Restricting the linear factor by the powered cut and the cover factor by
its projection is removal of the complement. -/
theorem kpSection_tensorCutAt (v : Global.FinitePlace K) (S : KPSectionCut ((L) (.inl v)))
    {f f' : Tensors} {u u' : Covers}
    (h : ∀ w, w ≠ .inl v → f' w = f w ∧ u' w = u w)
    (hl : f' (.inl v) = S.linear n (f (.inl v)))
    (hu : u' (.inl v) = S.cover (τ (.inl v)) (u (.inl v))) :
    kpTraceTensorCutAt D v S.carrierᶜ f u f' u' := by
  refine ⟨h, fun g => ?_, fun y => ?_⟩
  · simp [hl, KPSectionCut.linear, Set.indicator, ite_not]
  · simp [hu, KPSectionCut.cover, Set.indicator, ite_not,
      NormalizedTwoCocycle.Extension.projection]

/-- A single cut retaining the target power isolates its class in both split
averages for every realization of that cut with scalar-invariant linear factors. -/
def KPSectionTensorIsolation (v : Global.FinitePlace K) (x : X) (f : Tensors) (u : Covers)
    (S : KPSectionCut ((L) (.inl v))) : Prop :=
  letI := C.topology
  letI := C.group
  (B) (.inl v) (x ^ n) ∈ S.carrier ∧ ∀ (f' : Tensors) (u' : Covers),
    kpTraceTensorCutAt D v S.carrierᶜ f u f' u' → kpTraceTensorFactors D C.ε.val f' u' →
    (∀ (w : V) (a : (KTheory.placeCompletion K w)ˣ), a ^ n = 1 →
      ∀ g, f' w (scalar a * g) = f' w g) → KPSectionIsolatedPair C (F f') (U u') x

set_option maxHeartbeats 1500000 in
theorem exists_kpSectionTensorIsolation [α.IsHaarMeasure] (v : Global.FinitePlace K)
    {x : X} (hx : IsRegularSemisimple (x ^ n)) {f : Tensors} {u : Covers}
    (hf : letI := C.topology; kpTraceTensorFactors D C.ε.val f u) :
    ∃ S, KPSectionTensorIsolation C hr α v x f u S := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  obtain ⟨ht, hlc, hsc, hc⟩ := kpTrace_adelic_topology K r
  let : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  obtain ⟨hscM, hlcM⟩ := kpSplitCentreQuotient_countable_lc D C.levels C.proj
  let := kpSplitCentreQuotient_t2Space D C.levels C.proj hr.ne' hA
  have hp := (kpSplitCentreQuotientProjection_isOpenQuotientMap D C.levels C.proj hr.ne').continuous
  have h₁ := hf.restrictedLinear D
  have h₂ := hf.restrictedCover D C.levels C.proj
  have hF : HasCompactSupport (F f) :=
    (kpTraceNormalizedSplit_test (kpTraceNormSplit hr.ne').symm α 1 h₁.cont h₁.compact).2
  have hU : HasCompactSupport (U u) := (kpTraceNormalizedSplit_test
    (kpTraceCoverSplit D C.levels C.proj hr.ne' hA) α 1 h₂.cont h₂.compact).2
  let Ω := (fun g : H => g.val ^ n) '' tsupport (F f) ∪
    (fun g : M => (π g).val) '' tsupport (U u)
  have hΩ : IsCompact Ω := (hF.isCompact.image (continuous_subtype_val.pow n)).union
    (hU.isCompact.image (continuous_subtype_val.comp hp))
  obtain ⟨S, hxS, hS⟩ := exists_kpSectionIsolationCut hΩ hx v
  refine ⟨S, hxS, fun f' u' hcut hf' hi => ?_⟩
  obtain ⟨hl, hu⟩ := kpTraceTensorCutAt.assemble D hr.ne' v C.levels C.proj hA hcut hf hf' α 1 1
  have hmem (y : X) (g : G) (hg : g⁻¹ * AdelicGL.rational K r y * g ∈ Ω)
      (hv : E (.inl v) (g⁻¹ * AdelicGL.rational K r y * g) ∈ S.carrier) : IsConj y (x ^ n) := by
    apply hS y ⟨g,hg⟩
    rw [map_mul, map_mul, map_inv, kpAdelicGLEval_rational] at hv
    exact (S.invariant _ (E (.inl v) g)).mp hv
  refine ⟨kpSection_linear_scalar hr α hi, ?_, ?_⟩
  · rintro y _ ⟨g, hg⟩
    obtain ⟨h₃, h₄⟩ := hl _ hg
    have he : (g⁻¹ * R y * g).val ^ n = g.val⁻¹ * AdelicGL.rational K r (y ^ n) * g.val := by
      rw [map_pow]
      change (g.val⁻¹ * AdelicGL.rational K r y * g.val) ^ n = _
      simpa only [inv_inv] using conj_pow (a := g.val⁻¹) (b := AdelicGL.rational K r y) (i := n)
    apply hmem _ g.val (Or.inl ⟨_, subset_tsupport _ h₃, he⟩)
    rw [← he, map_pow]
    exact not_not.mp h₄
  · rintro y _ ⟨g, hg⟩
    obtain ⟨h₃, h₄⟩ := hu _ hg
    have he : (π (g⁻¹ * q (σ (y ^ n)) * g)).val =
        (π g).val⁻¹ * AdelicGL.rational K r (y ^ n) * (π g).val := by
      rw [map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
        kpSplitCentreQuotientProjection_rational D σ hσ hr.ne']
    apply hmem _ (π g).val (Or.inr ⟨_, subset_tsupport _ h₃, he⟩)
    rw [← he]
    exact not_not.mp h₄

end Langlands.KazhdanPatterson
