import Langlands.Covering.KazhdanPatterson.KPSectionTensorComparison
import Langlands.Covering.KazhdanPatterson.KPSectionComplexSlice
import Langlands.Covering.KazhdanPatterson.KPSectionOperatorIsolation

/-! # Comparing tensor traces and recovering a finite star identity -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global KTheory AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open NormalizedTwoCocycle.Extension (projection)
open GeneralLinear (scalar)
open scoped NNReal Classical
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K] {r n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ r c)
local notation "V" => KTheory.NumberFieldPlace K
local notation "G" => AdelicGL K r
local notation "H" => AdelicGL.determinantNormOne K r
local notation "R" => kpTraceNormOneEmbedding K r
local notation "D" => C.datum
local notation "σ" => C.rationalLift
local notation "X" => RationalGL K r
local notation "hA" => fun a : rootsOfUnity n K => (show a ^ n = 1 from Subtype.ext a.property)
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)
local notation "τ" => (D).localCocycle
local notation "Δ" => adelicDeterminantNormOneRational K r
local notation "Tensors" => ∀ w : V, (L) w → ℂ
local notation "Covers" => ∀ w : V, (τ w).Extension → ℂ

open GlobalClassFieldTheory.Reciprocity NumberField IsDedekindDomain
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
variable (hr : 0 < r)
local notation "F" => kpTraceAdelicLinearTest hr.ne' n
local notation "U" => kpTraceAdelicCoverTest D C.levels C.proj hr.ne' hA

/-- Analytic hypotheses, matching at infinity on all slices, and the joint
geometric expansion for a pair of averaged tensors with specified trace values. -/
def KPSectionTensorTrace [MeasurableSpace H] [BorelSpace H] (μ : Measure H)
    (α : Measure ℝ≥0ˣ) (f : Tensors) (u : Covers) (l b : ℂ) : Prop :=
  letI := C.topology
  letI := C.group
  KPSectionTensorPair C f u ∧ KPSectionInfiniteSlices C f u ∧
    KPSectionOperatorExpansion C hr μ (F α 1 f) (U α 1 u) l b

variable [T2Space (AdelicGL K r)] [LocallyCompactSpace (AdelicGL K r)]
  [SecondCountableTopology (AdelicGL K r)]
  [T2Space (AdelicGL.determinantNormOne K r)] [LocallyCompactSpace (AdelicGL.determinantNormOne K r)]
  [SecondCountableTopology (AdelicGL.determinantNormOne K r)]
  [MeasurableSpace (AdelicGL.determinantNormOne K r)] [BorelSpace (AdelicGL.determinantNormOne K r)]
  (μ : Measure (AdelicGL.determinantNormOne K r)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
  [NumberField.IsTotallyComplex K]

set_option maxHeartbeats 1600000 in
/-- Sum the matched power orbits, with the finite factors given in twisted coordinates. -/
theorem kpSectionTensorTrace_compare {f : Tensors} {u : Covers} {l b : ℂ}
    (h : KPSectionTensorTrace C hr μ α f u l b)
    (hf : ∀ v, kpTraceFiniteMatch C v (f (.inl v)) (u (.inl v))) :
    l = ((n : ℂ) * kpSectionSplitScale n α) * b := by
  let := C.topology
  let := C.group
  obtain ⟨ht,hi,he⟩ := h
  apply he.compare
  intro x hx
  obtain ⟨a, ⟨z,hz,ha,hj⟩, hc⟩ := kpTraceStarFamily_of_elliptic C x hx
  apply kpSectionTensorRelation_of_match C hr μ α ht hx z hz
  rintro t (v | v)
  · rw [kpSectionLinearSlice_finite, kpSectionCoverSlice_finite]
    exact kpTraceFiniteMatch.to_place C v (hf v) hx.1 (hj v)
  · rw [ha, hc v (IsTotallyComplex.isComplex v)]
    exact hi x hx.1 t v

variable (v : Global.FinitePlace K)
local notation "Kv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "j" => WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "Sv" => kpTwistedStarMap (kpFinitePlace_natCast_ne_zero v)
  (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ)
  (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c
local notation "τv" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "B" => baseChange K Kv r

set_option maxHeartbeats 2400000 in
/-- For an isolated calibrated power class the trace equality recovers the twisted
star identity for a nonzero local measure when the other finite tests match. -/
theorem kpSectionTensorTrace_extract {f : Tensors} {u : Covers} {l b : ℂ}
    (h : KPSectionTensorTrace C hr μ α f u l b)
    (hf : ∀ i, i ≠ v → kpTraceFiniteMatch C i (f (.inl i)) (u (.inl i)))
    (ht : l = ((n : ℂ) * kpSectionSplitScale n α) * b)
    {x : X} (hx : IsRegularElliptic (x ^ n))
    (hiso : letI := C.topology
            letI := C.group
            KPSectionIsolatedPair C (F α 1 f) (U α 1 u) x)
    (hcal : ∃ d : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) μ,
      KPSectionCalibration hr n α x d.orbital v f) :
    HasKPSectionMatchedMeasure τv (f (.inl v)) (u (.inl v) ∘ (j).symm) (B x) (Sv (B x)) := by
  let := C.topology
  let := C.group
  obtain ⟨hpair,hi,he⟩ := h
  have hrel : KPSectionTensorRelation C hr μ α f u x hx := he.isolate_of_support ht hx hiso
  obtain ⟨a, ⟨z,hz,ha,hj⟩, hc⟩ := kpTraceStarFamily_of_elliptic C x hx
  obtain ⟨d,hd⟩ := hcal
  have hm : ∀ t w, w ≠ .inl v → kpTracePlaceMatch D w x (z w)
      (kpSectionLinearSlice w t (f w)) (kpSectionCoverSlice C w t (u w)) := by
    rintro t (i | i) hne
    · rw [kpSectionLinearSlice_finite, kpSectionCoverSlice_finite]
      exact kpTraceFiniteMatch.to_place C i (hf i (fun e => hne (congrArg Sum.inl e))) hx.1 (hj i)
    · rw [ha, hc i (IsTotallyComplex.isComplex i)]
      exact hi x hx.1 t i
  obtain ⟨ν,hn,hrg,hin,hmatch⟩ := kpSectionTensorRelation_extract C hr μ α v hpair hx z hz hm hrel d hd
  refine ⟨ν,hn,hrg,hin,?_⟩
  have heq := kpTrace_coverOrbitalIntegral_equiv j
    (WeilHilbertSymbol.kpTraceTwistedEquiv_right hζ c C.hc C.ρ C.hJ C.s C.hs v) (B x)
    (z (.inl v)) ν (u (.inl v))
  have hs : j (z (.inl v)) = Sv (B x) := hj v
  rw [← hs, ← map_pow]
  exact (congrArg (fun t => (kpTracePlaceWeyl (x ^ n) (.inl v) : ℂ) * t) heq).trans hmatch.symm

end Langlands.KazhdanPatterson
