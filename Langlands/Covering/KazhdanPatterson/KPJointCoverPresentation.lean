import Langlands.Covering.KazhdanPatterson.KPJointCoverTrace
import Langlands.Covering.KazhdanPatterson.KPSphericalOrbitalTransfer

/-! # Normalized word convolutions on the covering quotient -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option Elab.async false
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory Global KTheory GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open Langlands.Analysis Langlands.TraceFormula Langlands.HarmonicAnalysis RestrictedTensor
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
local notation "D" => C.datum
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels

variable {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
    (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [hfin : IsFiniteMeasure ν]
    (V : Finset (FinitePlace K))
local notation "H" => Lp ℂ 2 ν
local notation "W" => {v : FinitePlace K // v ∉ V}
open KPArchRadial Langlands.Covering.CentralCover BaseChange
open NumberField hiding FinitePlace InfinitePlace
local notation "σ" => fun v : V => kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ
local notation "G" => fun v : V => ((σ) v).Extension
local notation "j" => fun v : V => kpFinitePlaceTwistedAdelicEmbedding hζ v.val 0 C.hc C.ρ C.hJ C.s C.hs
local notation "j₀" => fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs
open Langlands.Analysis.OperatorIdeals Correspondence Unramified JacquetLanglands
open scoped NNReal
open HarmonicAnalysis.Distribution
variable (hv : ∀ w : {v : FinitePlace K // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n)
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
variable
    [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
    [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
    (μ : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum))
local notation "E" => (D).cocycle.Extension
local notation "M" => E ⧸ kpSplitCentreLift D
local notation "R" => kpSplitCentreQuotientAction D ν hν
local notation "Words" => List (W × ℕ × ℤ)

/-- A single initial operator whose left translates by mixed words act by
convolution against `k`, with the prescribed genuine discrete traces. -/
def JointCoverPresentation (k : Words → M → ℂ) (z : ℂ) (t : Words → ℂ) : Prop :=
  ∃ B : H →L[ℂ] H, IsTraceClass (C.jointCoverDiscrete hν B) ∧ ∀ l : Words,
    let J := C.jointTameOperator hν hv (tameLetters l) * B
    Continuous (k l) ∧ HasCompactSupport (k l) ∧
    (∀ x, J x = ∫ g, k l g • R g x ∂μ) ∧
    t l = (jointMomentScale V l * z) * operatorTrace (C.jointCoverDiscrete hν J)

private local instance : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
private local instance : T2Space M := kpSplitCentreQuotient_t2Space D C.levels C.proj (by decide)
  (fun b => Subtype.ext b.property)
private local instance : SecondCountableTopology M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).1
private local instance : LocallyCompactSpace M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).2

omit hfin [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
    [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)] in
/-- Trace class on genuine discrete input is preserved by left multiplication. -/
theorem jointCoverDiscrete_traceClass {B : H →L[ℂ] H}
    (ht : IsTraceClass (C.jointCoverDiscrete hν B)) (J : H →L[ℂ] H) :
    IsTraceClass (C.jointCoverDiscrete hν (J * B)) := by
  unfold jointCoverDiscrete
  rw [mul_assoc]
  exact isTraceClass_postcomp _ _ ht

variable (hV : V.Nonempty)
    [MeasurableSpace (kpPureArchimedeanSubgroup C.datum)]
    [BorelSpace (kpPureArchimedeanSubgroup C.datum)] (β : Measure (kpPureArchimedeanSubgroup C.datum))
    (S : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ)))
    [MeasurableSpace (kpFiniteAdelicCover C.datum)] [BorelSpace (kpFiniteAdelicCover C.datum)]
    (η : Measure (kpFiniteAdelicCover C.datum)) [η.IsHaarMeasure]
    [∀ v : V, MeasurableSpace (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension]
    [∀ v : V, letI := (S v).topology; BorelSpace (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension]
    (m : ∀ v : V, Measure (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension)
    [∀ v : V, letI := (S v).topology; (m v).IsHaarMeasure]

local notation "top" => fun v : V => (S v).topology
local notation "tg" => fun v : V => (S v).isTopologicalGroup
local notation "sc" => fun v : V => localSplit_secondCountableTopology ((σ) v) (S v)
local notation "hc" => fun v : V => C.continuous_twisted_orbit v.val (S v) ν hν hfin
local notation "F" => fun v : V => GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.val).Completion
variable [β.IsHaarMeasure] [μ.IsHaarMeasure]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
    {he : Even n} (T : ∀ v : NumberField.InfinitePlace K, MatchingOperator v C he)
    (a : (∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (placeCompletion K (.inr v))) → ℂ)
    (ha : Integrable (jointTransfer T a) β)
local notation "A₀" => C.genuineArchKernel hν β (jointTransfer T a) ha
local notation "d" => C.jointCoverNormalization V β hv hV S η m α μ
local notation "ε" => fun v => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "κ" => fun v => WeilHilbertSymbol.kpFinitePlaceLocalCocycle (r := 2) hζ v 0 C.hc C.ρ
local notation "χ" => fun v => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "e₀" => kpTraceCoverSplit D C.levels C.proj (by decide : (2 : ℕ) ≠ 0)
  (fun b => Subtype.ext b.property)

/-- The initial projected operator is trace class by fixed-level smoothing,
with no further bounds required after inserting the outside letters. -/
theorem jointCoverPresentation (hca : Continuous a) (hka : HasCompactSupport a)
    (hT : ∀ v, MatchesSplitScalar (T v)) (f : ∀ v : V, SchwartzBruhat ((F) v)) :
    letI : ∀ v, TopologicalSpace ((G) v) := top
    letI : ∀ v, IsTopologicalGroup ((G) v) := tg
    letI : ∀ v, SecondCountableTopology ((G) v) := sc
    ∀ u : ∀ v : V, SchwartzBruhat ((G) v),
    KPGenuineLevelTraceClass («G» := G) hν C.ε.val j₀ (C.outsideLevel V hv) j A₀ →
    (∀ v : V, IsAntiGenuine (inl ((σ) v)) ((ε) v.val).val (u v) ∧
      KPStarOrbitalMatch (kpFinitePlace_natCast_ne_zero v.val) ((κ) v.val) ((χ) v.val) 0 (f v) (u v)) →
    let t := kpJointFiniteCover C V (fun v => u v)
    C.JointCoverPresentation hν V hv μ
      (fun l => kpJointCoverTest T (kpJointSplitSource α a) (C.jointTameTest hv (tameLetters l) t)) d
      (C.genuineLevelTrace (A := G) V hv hν m j hc A₀ u) := by
  let : ∀ v, TopologicalSpace ((G) v) := top
  have : ∀ v, IsTopologicalGroup ((G) v) := tg
  have : ∀ v, SecondCountableTopology ((G) v) := sc
  have : ∀ v, T2Space ((G) v) := fun v => (S v).t2Space
  have : ∀ v, LocallyCompactSpace ((G) v) := fun v => (S v).locallyCompactSpace
  have : ∀ v, TotallyDisconnectedSpace ((G) v) := fun v => by
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
      (HeightOneSpectrum.adicAbv K v.val).Completion 2
    exact (S v).totallyDisconnectedSpace
  intro u ht hm t
  have h := kpJointFiniteData_of_selected C V (fun v => f v) (fun v => u v)
    (C.tameUnitTransfer_of_unrestricted kpUnitHeckeUnrestricted) hv hm
  have hs := kpJointFiniteSchwartz_of_selected C V hv S f u
  have hu := kpJointFiniteUnits.selected C V (fun v => f v) (fun v => u v)
  obtain ⟨hk,hK⟩ := (hu.full T h hs hca hka).2
  refine ⟨C.jointCoverOperator hν α μ hk hK, ?_, fun l => ?_⟩
  · have hi : ∀ p q, p ≠ q → ∀ g b, Commute ((j) p g) ((j) q b) := by
      intro p q hpq g b
      exact kpFinitePlaceAdelicEmbedding_commute (hJ := C.hJ) (hs := C.hs) (fun h => hpq (Subtype.ext h))
        (kpFinitePlaceTwistedCoverEquiv hζ p.val 0 C.hc C.ρ g) (kpFinitePlaceTwistedCoverEquiv hζ q.val 0 C.hc C.ρ b)
    have ho : ∀ p g w, ∀ b ∈ C.outsideLevel V hv w, Commute ((j) p g) ((j₀) w b) := by
      intro p g w b _
      exact kpFinitePlaceAdelicEmbedding_commute (hJ := C.hJ) (hs := C.hs)
        (fun h : p.val = w.val => w.property (h ▸ p.property))
        (kpFinitePlaceTwistedCoverEquiv hζ p.val 0 C.hc C.ρ g) (kpFinitePlaceTwistedCoverEquiv hζ w.val 0 C.hc C.ρ b)
    have hcomm := fun (p : V) g => C.genuineArchKernel_comm hν β (jointTransfer T a) ha p.val g
    have htc := (kpGenuineOutsideCompression_tests («G» := G) hν C.ε.val j₀ (C.outsideLevel V hv)
      j A₀ ho hcomm m hc hi ht u).1
    rw [C.jointCoverOperator_selected hν V β hv hV S η m α μ T a ha f u h hk hK] at htc
    have hz := C.jointCoverNormalization_ne_zero V β hv hV S η m α μ
    simpa only [smul_smul, inv_mul_cancel₀ hz, one_smul] using isTraceClass_smul (d)⁻¹ _ htc
  · have hw := jointStandardWord.matching C hv (C.jointTameHaar hv) (C.jointTameHaar_isHaar hv)
      (tameLetters l) kpSphericalOrbitalTransfer (fun v => f v) (fun v => u v) hm
    have hsw := jointStandardWord.schwartz C hv (C.jointTameHaar hv) (C.jointTameHaar_isHaar hv)
      (tameLetters l) hs
    have huw := C.jointTameTest_units hv (tameLetters l) hu
    obtain ⟨hk',hK'⟩ := (huw.full T hw hsw hca hka).2
    have hn := kpTraceNormalizedSplit_test e₀ α (n : ℂ) hk' hK'
    erw [hw.fullCoverTest_normalized α a hT] at hn
    refine ⟨hn.1,hn.2,?_,?_⟩
    · intro x
      rw [C.jointTameOperator_word hν hv (tameLetters l) α μ hk hK h hk' hK']
      exact jointCoverOperator.apply C hν α μ hk' hK' hw hT x
    · rw [C.jointTameOperator_word hν hv (tameLetters l) α μ hk hK h hk' hK', mul_assoc]
      exact C.genuineLevelTrace_global hν V hv hV β S η m α μ T a ha hca hka f l u h hk' hK'

end Langlands.KazhdanPatterson.KPTraceCoverData
