import Langlands.Covering.KazhdanPatterson.KPRankTwoRegularPowerOrbitStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoJointHeightDifference
import Langlands.Covering.KazhdanPatterson.KPJointStandardWord
import Langlands.Covering.KazhdanPatterson.KPLabelConvolutionWordStatement
import Langlands.Covering.KazhdanPatterson.KPArchJointCoordinates

/-! # Regular orbital integrals with outside Hecke words -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 6700000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global KTheory BaseChange JacquetLanglands KPArchRadial RankTwoMoments
open TraceFormula QuotientIntegration GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open HarmonicAnalysis HarmonicAnalysis.Distribution KPTraceCoverData
open NumberField hiding FinitePlace InfinitePlace
open NormalizedTwoCocycle.Extension (inl)
open scoped NNReal Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

/-- On the orbit of a root with regular power, the global integrals agree even
with a single infinite-place weight. A finite-place weight changes just one
local factor in the product for the difference. -/
def KPRegularOrbitBalance {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
    (A : (∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (KTheory.placeCompletion K (.inr v))) → ℂ)
    (f : ∀ v : FinitePlace K, GeneralLinear 2 (KTheory.placeCompletion K (.inl v)) → ℂ)
    (u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ)
    (F : AdelicGL.determinantNormOne K 2 → ℂ)
    (U : C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum → ℂ) : Prop :=
  letI := C.topology
  letI := C.group
  let hr := (by decide : (2 : ℕ) ≠ 0)
  let hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 C.hc C.ρ C.hJ C.s C.hs C.hcoeff C.hTor
  ∀ x : GeneralLinear 2 K, ∀ hx : IsRegularSemisimple (x ^ n),
    ∃ s, ∃ hs : kpTraceStarFamily C x s, ∃ S₀ : Finset (FinitePlace K), ∀ S, S₀ ⊆ S →
    ∀ {η} (e : OrbitEvaluationData S x η),
    (∫ q, twistedOrbitFunction (MonoidHom.id _) (kpTraceNormOneEmbedding K 2 x) F q ∂η) =
      (∫ q, kpTraceProjectedOrbit C.datum C.rationalLift hσ hr C.levels C.proj 1 x hx
        (kpTrace_good_power C hx) U q ∂η) ∧
    (∀ (v : NumberField.InfinitePlace K) W l, OrbitWeightAt hr x (.inr v) W l →
      orbitWeightDifference C x hx η F U W = 0) ∧
    let β := fun w => baseChange K (KTheory.placeCompletion K w) 2 x
    let a₀ := fun t : ∀ v : NumberField.InfinitePlace K, OrbitCoordinate x (.inr v) =>
      A (fun v => twistedOrbitFunction (MonoidHom.id _) (β (.inr v)) id (t v))
    let f₀ := fun v => twistedOrbitFunction (MonoidHom.id _) (β (.inl v)) (f v)
    let u₀ := fun v => kpTraceCoverOrbit (C.datum.localCocycle (.inl v)) (β (.inl v))
      (hs.choose (.inl v)) (u v)
    ∀ (v : S) W l, OrbitWeightAt hr x (.inl v.val) W l →
      orbitWeightDifference C x hx η F U W = infiniteOrbitFactor x e.ν a₀ *
        ((finiteOrbitFactor x v.val (e.ρ v) (fun q => (l q : ℂ) * f₀ v.val q) -
          finiteOrbitFactor (x ^ n) v.val (e.ρ v) (fun q => (l q : ℂ) * u₀ v.val q)) *
          ∏ w ∈ Finset.univ.erase v, finiteOrbitFactor x w.val (e.ρ w) (f₀ w.val)) * e.c

section Selected
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
local notation "σ" => fun v => kpFinitePlaceTwistedCocycle hζ v 0 C.hc C.ρ
local notation "ε" => fun v => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "κ" => fun v => WeilHilbertSymbol.kpFinitePlaceLocalCocycle (r := 2) hζ v 0 C.hc C.ρ
local notation "H" => fun v => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
attribute [local irreducible] CentralTwoCocycle.pointwiseMul

/-- Selected finite hypotheses of `KPTraceCoverData.jointStandardWord.matching`. -/
def KPSelectedStarMatch (V : Finset (FinitePlace K))
    (f : ∀ v : V, GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.val).Completion → ℂ)
    (u : ∀ v : V, ((σ) v.val).Extension → ℂ) : Prop :=
  ∀ v : V, IsAntiGenuine (inl ((σ) v.val)) ((ε) v.val).val (u v) ∧
    KPStarOrbitalMatch (kpFinitePlace_natCast_ne_zero v.val) ((κ) v.val) ((H) v.val) 0 (f v) (u v)
end Selected

/-- Regular orbital balance for the two full kernels after the same word of
standard tests and adjoints has been inserted at tame finite places. -/
def KPRankTwoRegularWordOrbitStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ 2 0),
  letI := C.topology
  letI := C.group
  letI := C.datum.adelicTopology
  haveI := C.datum.adelic_isTopologicalGroup C.levels
  let Γ := kpPureArchimedeanSubgroup C.datum
  let hr := (by decide : (2 : ℕ) ≠ 0)
  let d := kpTraceCoverSplit C.datum C.levels C.proj hr (fun b => Subtype.ext b.property)
  ∀ [MeasurableSpace ℝ≥0ˣ] [BorelSpace ℝ≥0ˣ] (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
    (V : Finset (FinitePlace K))
    (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n),
  let τ := fun v : FinitePlace K => kpFinitePlaceTwistedCocycle hζ v 0 C.hc C.ρ
  let Fv := fun v : FinitePlace K => (HeightOneSpectrum.adicAbv K v).Completion
  ∀ (f : ∀ v : V, GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.val).Completion → ℂ)
    (u : ∀ v : V, (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension → ℂ),
    KPSelectedStarMatch C V f u →
  let t := kpJointFiniteCover C V u
  ∀ (b : Γ → ℂ) (k : C.datum.cocycle.Extension → ℂ), Continuous k → HasCompactSupport k →
    (∀ a x, k (inl C.datum.cocycle a * x) = (C.ε.val a : ℂ)⁻¹ * k x) →
    (∀ (g : Γ) (y : kpFiniteAdelicCover C.datum), k (g.val * y.val) = b g * finiteCoverTensor C.datum C.ε.val⁻¹ t y) →
  let W := {v // v ∉ V}
  let G := fun w : W => (τ w.val).Extension
  let S := fun w : W => C.tameSplit w.val (hv w)
  let tG : ∀ w, TopologicalSpace (G w) := fun w => (S w).topology
  let tg : ∀ w, IsTopologicalGroup (G w) := fun w => (S w).isTopologicalGroup
  let t₂ : ∀ w, T2Space (G w) := fun w => by
    have := LocalFieldTopology.generalLinear_t2Space (Fv w.val) 2
    exact (S w).t2Space
  let ms : ∀ w, MeasurableSpace (G w) := fun _ => borel _
  let bs : ∀ w, BorelSpace (G w) := fun _ => ⟨rfl⟩
  ∀ (μw : ∀ w, Measure (G w)) [hμw : ∀ w, (μw w).IsHaarMeasure],
  let ϖ := fun w : W => (LocalFieldData.ofInstances (Fv w.val)).uniformizerUnit
  let j := fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs
  let U := fun w : W => kpLiftOpenSubgroup (τ w.val) (S w)
  let hU := fun w : W => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
  let T := fun w : W => kpCoverStandardTest (τ w.val) (μw w) (U w) (hU w) (ϖ w)
  let L := W × Fin 3 × Bool
  ∀ l : List L,
  let k' := kpTraceInsertWord (X := fun s : L => G s.1) (fun s => μw s.1) (fun s => ⇑(j s.1))
    (fun s => ⇑(kpTraceWordTest (m := 1) μw U hU T s)) l k
  let f' := kpJointWordLinear l (kpJointFiniteLinear V f)
  let u' := C.jointStandardWord hv μw hμw l t
  let a := kpArchRegularPullback C b ∘ (jointCoordinates K).symm
  KPRegularOrbitBalance C (kpJointSplitSource α a) f' u'
    (kpTraceNormalizedSplit (kpTraceNormSplit hr).symm α 1 (kpJointFullLinearTest a f'))
    (kpTraceNormalizedSplit d α (n : ℂ) k')

end Langlands.KazhdanPatterson
