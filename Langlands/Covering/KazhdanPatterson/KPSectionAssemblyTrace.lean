import Langlands.Covering.KazhdanPatterson.KPSectionAssembly

/-! # Comparing and extracting traces of assembled tests -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global TraceFormula KTheory BaseChange JacquetLanglands KPArchRadial
open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "V" => Global.FinitePlace K
local notation "W" => KTheory.NumberFieldPlace K
local notation "D" => C.datum
local notation "G" => AdelicGL K (r+1)
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "σ" => C.rationalLift
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "L" => fun i => GeneralLinear (r+1) (KTheory.placeCompletion K i)
local notation "τ" => (D).localCocycle
local notation "hA" => fun a : rootsOfUnity n K => (show a ^ n = 1 from Subtype.ext a.property)
local notation "hr" => Nat.succ_ne_zero r
local notation "Tensors" => ∀ i : W, (L) i → ℂ
local notation "Covers" => ∀ i : W, (τ i).Extension → ℂ
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "π" => kpSplitCentreQuotientProjection D hr
local notation "F" => kpTraceAdelicLinearTest hr n
local notation "U" => kpTraceAdelicCoverTest D C.levels C.proj hr hA

/-- Both trace values come from Haar measures related by projection. The
split parameter measure is fixed independently of this choice. -/
def KPSectionOperatorTraces (α : Measure ℝ≥0ˣ) (f : Tensors) (u : Covers) (a b : ℂ) : Prop :=
  letI := C.topology
  letI := C.group
  letI := (D).adelicTopology
  letI := (D).adelic_isTopologicalGroup C.levels
  letI := kpTraceNormOneRational_discrete K (r+1)
  letI := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj hr
  ∃ (_ : MeasurableSpace M) (_ : BorelSpace M) (_ : MeasurableSpace H) (_ : BorelSpace H)
    (μ : Measure M) (_ : μ.IsHaarMeasure) (_ : μ.IsMulRightInvariant)
    (ν : Measure H) (_ : ν.IsHaarMeasure) (_ : ν.IsMulRightInvariant),
    μ.map π = ν ∧ kpTraceOperatorTrace Δ ν (F α 1 f) a ∧ kpTraceOperatorTrace Γ μ (U α 1 u) b

namespace KPSectionAuxiliaries.Assembled
variable {C} [IsTotallyComplex K] {v w : Global.FinitePlace K} {x : RationalGL K (r+1)}
  {P : KPSectionAuxiliaries C v w x}
  [MeasurableSpace (GeneralLinear (r+1) ℂ)] [BorelSpace (GeneralLinear (r+1) ℂ)]
  {m : Measure (GeneralLinear (r+1) ℂ)} [m.IsHaarMeasure]
  {l : GeneralLinear (r+1) (KTheory.placeCompletion K (.inl v)) → ℂ}
  {t : (C.datum.localCocycle (.inl v)).Extension → ℂ} {j : ℕ}
  {f : ∀ i : KTheory.NumberFieldPlace K, GeneralLinear (r+1) (KTheory.placeCompletion K i) → ℂ}
  {u : ∀ i : KTheory.NumberFieldPlace K, (C.datum.localCocycle i).Extension → ℂ}
  {α : Measure ℝ≥0ˣ} [α.IsHaarMeasure] {a b : ℂ}

theorem tensorTrace (h : P.Assembled m l t j f u) (hw : w ≠ v) (hl : C.LocalTest (.inl v) l t)
    (ht : KPSectionOperatorTraces C α f u a b) :
    ∃ (_ : MeasurableSpace H) (_ : BorelSpace H) (ν : Measure H)
      (_ : ν.IsHaarMeasure) (_ : ν.IsMulRightInvariant),
      KPSectionTensorTrace C (Nat.succ_pos r) ν α f u a b := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  let := kpTraceNormOneRational_discrete K (r+1)
  let := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj hr
  obtain ⟨_, _, s, hs, μ, _, _, ν, hν, hν', hm, ha, hb⟩ := ht
  exact ⟨s, hs, ν, hν, hν', kpSectionTensorTrace_of_support C (Nat.succ_pos r) α hm
    (h.factors hl) (P.support hw h.away) (kpSectionInfiniteSlices_of_archPowerFactors C m _ _ h.arch)
    ha hb⟩

theorem match_away (h : P.Assembled m l t j f u) (i : V) (hi : i ≠ v) :
    kpTraceFiniteMatch C i (f (.inl i)) (u (.inl i)) := by
  rw [(h.away i hi).1,(h.away i hi).2]
  exact (P.pair i).matches_star

/-- Matching at the distinguished place gives the trace equality for every power. -/
theorem compare (h : P.Assembled m l t j f u) (hw : w ≠ v) (hl : C.LocalTest (.inl v) l t)
    (hm : kpTraceFiniteMatch C v l t) (ht : KPSectionOperatorTraces C α f u a b) :
    a = ((n : ℂ) * kpSectionSplitScale n α) * b := by
  obtain ⟨htop, hlc, hsc, hc⟩ := kpTrace_adelic_topology K (r+1)
  let : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  obtain ⟨_, _, ν, _, _, hν⟩ := h.tensorTrace hw hl ht
  apply kpSectionTensorTrace_compare C (Nat.succ_pos r) ν α hν
  intro i
  by_cases hi : i = v
  · subst i; rw [h.linear,h.cover]; exact hm
  exact h.match_away i hi

local notation "Kv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "e" => WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "Sv" => kpTwistedStarMap (kpFinitePlace_natCast_ne_zero v)
  (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ)
  (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c
local notation "τv" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "B" => baseChange K Kv (r+1)

/-- An isolated trace equality recovers matching for the distinguished test. -/
theorem extract (h : P.Assembled m l t 0 f u) (hw : w ≠ v) (hl : C.LocalTest (.inl v) l t)
    (hx : IsRegularElliptic (x ^ n)) (ht : KPSectionOperatorTraces C α f u a b)
    (he : a = ((n : ℂ) * kpSectionSplitScale n α) * b)
    (hiso : letI := C.topology
            letI := C.group
            KPSectionIsolatedPair C (F α 1 f) (U α 1 u) x) :
    HasKPSectionMatchedMeasure τv l (t ∘ (e).symm) (B x) (Sv (B x)) := by
  obtain ⟨htop, hlc, hsc, hc⟩ := kpTrace_adelic_topology K (r+1)
  let : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  obtain ⟨_, _, ν, _, _, hν⟩ := h.tensorTrace hw hl ht
  obtain ⟨d⟩ := kpTrace_linear_measures ν x (kpTrace_elliptic_of_power x hx).1
  have hcal := kpSectionCalibration_of_archPowerFactors C m (Nat.succ_pos r) α hx d v h.arch
    (fun i hi => by rw [(h.away i hi).1]; exact P.detects i) (h.factors hl)
  rw [← h.linear, ← h.cover]
  exact kpSectionTensorTrace_extract C (Nat.succ_pos r) ν α v hν h.match_away he hx hiso ⟨d,hcal⟩

end KPSectionAuxiliaries.Assembled
end Langlands.KazhdanPatterson
