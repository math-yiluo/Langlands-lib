import Langlands.Covering.KazhdanPatterson.KPTraceWordTail
import Langlands.Covering.KazhdanPatterson.KPTraceCorrectedWord

/-! # Simultaneous matching after finite changes to the cover level -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction
namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
set_option maxRecDepth 8192
local notation "Z" => Subgroup.center (D).cocycle.Extension
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open scoped NNReal
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
variable {S₀ : Finset (Global.FinitePlace K)}
local notation "W" => {v // v ∉ S₀}
local notation "Letter" => W × Fin (r + 2) × Bool
local notation "i" => fun v : W => (Sum.inl v.val : V)
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
open GeneralLinear.Iwasawa (IsUniformizingElement)

open private KPTraceCoverData.linear_letter KPTraceCoverData.cover_letter from
  Langlands.Covering.KazhdanPatterson.KPTraceSphericalWords

local notation "E" => fun w : W => ((σ₀) w).Extension
local notation "Δ" => ∀ w : W, (E) w →* rootsOfUnity n (HeightOneSpectrum.adicAbv K w.val).Completion
local notation "tame" => kpNumberFieldTamePlaces (K := K) n


namespace CorrectedPlaces
/-- The coordinate family for inserting outside Hecke words. -/
def coordinate
    {Ω : Z →* ℂˣ} {T : Finset (Global.FinitePlace K)} {hv : ∀ w : W, (i) w ∈ tame} {δ : Δ}
    (hδ : C.CorrectedPlaces Ω S₀ T hv δ) (w : W) : (E) w ≃* B ((i) w) :=
  C.correctedCoordinate w.val (hδ.2.2 w).1.equiv

theorem coordinate_apply
    {Ω : Z →* ℂˣ} {T : Finset (Global.FinitePlace K)} {hv : ∀ w : W, (i) w ∈ tame} {δ : Δ}
    (hδ : C.CorrectedPlaces Ω S₀ T hv δ) (w : W) (x : (E) w) :
    hδ.coordinate C w x = C.traceLocalEquiv w.val ((hδ.2.2 w).1.equiv x) := by
  rw [coordinate, C.correctedCoordinate_apply]

theorem coordinate_homeo
    {Ω : Z →* ℂˣ} {T : Finset (Global.FinitePlace K)} {hv : ∀ w : W, (i) w ∈ tame} {δ : Δ}
    (hδ : C.CorrectedPlaces Ω S₀ T hv δ) (w : W) :
    letI := C.topology
    letI := (C.tameSplit w.val (hv w)).topology
    IsHomeomorph (hδ.coordinate C w) := by
  let := C.topology
  let := (C.tameSplit w.val (hv w)).topology
  rw [coordinate, C.correctedCoordinate_eq]
  exact (C.localCoverChange_homeo w.val (hv w) (hδ.2.2 w).1).comp
    (C.traceLocalHomeomorph w.val (C.tameSplit w.val (hv w))).symm.isHomeomorph

/-- All outside factors use the linear unit and the corresponding corrected
cover unit, each scaled by the chosen central measure. -/
def Units
    {Ω : Z →* ℂˣ} {T : Finset (Global.FinitePlace K)} {hv : ∀ w : W, (i) w ∈ tame} {δ : Δ}
    (hδ : C.CorrectedPlaces Ω S₀ T hv δ) [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (p : ∀ w : V, Measure (Subgroup.center (B w)))
    (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, B w → ℂ) : Prop :=
  ∀ w : W, f ((i) w) = @scaledLinearUnit K _ _ r w.val
    (inferInstanceAs (MeasurableSpace (Subgroup.center ((L) ((i) w))))) (m ((i) w)) ∧
    u ((i) w) = C.correctedCoverUnit w.val (p ((i) w)) (hδ.2.2 w).1.equiv

end CorrectedPlaces

/-- Spherical transfer for every word, including words meeting the support
of the corrections. -/
theorem RealizesTensor.matchingCorrected [MeasurableSpace (Subgroup.center H)] [MeasurableSpace (Subgroup.center M)]
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {α : Measure ℝ≥0ˣ} {ν : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {b t : ℂ} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ} {ψ : Subgroup.center M →* ℂˣ}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η₀ : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    (h : C.RealizesTensor α ν ρ m p b t χ Ω ψ ξ η₀)
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w, (m w).IsHaarMeasure]
    {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (hmatch : C.MatchingWithTail S₀ m p ξ η₀ f u) (ho : KPSphericalOrbitalTransferStatement) (hr : 2 ≤ r+1)
    {T : Finset (Global.FinitePlace K)} {hv : ∀ w : W, (i) w ∈ tame} {δ : Δ}
    (hδ : C.CorrectedPlaces Ω S₀ T hv δ) (hu : hδ.Units C m p f u) :
    letI := C.topology
    letI := C.group
    ∀ [∀ w : V, BorelSpace (Subgroup.center (B w))] [∀ w, (p w).IsHaarMeasure],
    let G := fun w : W => ((σ₀) w).Extension
    let S := fun w : W => C.tameSplit w.val (hv w)
    let topG : ∀ w, TopologicalSpace (G w) := fun w => (S w).topology
    let tg : ∀ w, IsTopologicalGroup (G w) := fun w => (S w).isTopologicalGroup
    let t₂ : ∀ w, T2Space (G w) := fun w => by
      have := LocalFieldTopology.generalLinear_t2Space (HeightOneSpectrum.adicAbv K w.val).Completion (r+1)
      exact (S w).t2Space
    let _sc : ∀ w, SecondCountableTopology (G w) := fun w =>
      localSplit_secondCountableTopology ((σ₀) w) (S w)
    let ms : ∀ w, MeasurableSpace (G w) := fun _ => borel _
    let bs : ∀ w, BorelSpace (G w) := fun _ => ⟨rfl⟩
    ∀ (μt : ∀ w, Measure (G w)) [∀ w, (μt w).IsHaarMeasure]
      (ϖ : ∀ w : W, (HeightOneSpectrum.adicAbv K w.val).Completionˣ),
    (∀ w : W, IsUniformizingElement (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K w.val).Completion) (ϖ w)) →
    let U := fun w : W => kpLiftOpenSubgroup ((σ₀) w) (S w)
    let hU := fun w : W => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
    let F := fun w : W => kpCoverStandardTest ((σ₀) w) (μt w) (U w) (hU w) (ϖ w)
    let a := fun w : W => ⇑(hδ.coordinate C w)
    (∀ l : List Letter, C.MatchingFactors m p ξ η₀ (kpTraceLinearInsert l f)
      (kpTraceCoverInsert (G := G) μt U hU D F i a l u)) := by
  let := C.topology
  let := C.group
  intro _ _ G S topG tg t₂ sc ms bs μt hμt ϖ hϖ U hU F a
  have lc : ∀ w, LocallyCompactSpace (G w) := fun w => by
    have := LocalFieldTopology.generalLinear_locallyCompactSpace (HeightOneSpectrum.adicAbv K w.val).Completion (r+1)
    exact (S w).locallyCompactSpace
  let := (D).adelicTopology
  refine MatchingWithTail.words C (G := G) μt U hU F a hmatch (h.averages C) ?_ ?_ ?_
  · exact fun w => C.continuous_restrictedCentre w.val Ω _ (h.2.2.2.2.1 w.val) h.1.2.1
  · exact fun w => (hδ.coordinate_homeo C w).continuous
  · intro w l
    obtain ⟨ht₂,hlc,hsc⟩ := kpTrace_place_topology K (r+1) ((i) w)
    obtain ⟨ht₂',hlc',hsc'⟩ := kpTrace_local_cover_topology ((D).localCocycle ((i) w)) (C.proj _)
    have hp := @correctedSphericalPair K _ _ n r _ hζ c C w.val (hv w)
      (inferInstanceAs (MeasurableSpace (Subgroup.center ((L) ((i) w)))))
      (inferInstanceAs (BorelSpace (Subgroup.center ((L) ((i) w))))) _
      (m ((i) w)) (p ((i) w)) (inferInstanceAs (m ((i) w)).IsHaarMeasure)
      ht₂' hlc' hsc' _ _ χ Ω h.1 (ξ ((i) w)) (η₀ ((i) w)) (h.2.2.2.1 w.val) (h.2.2.2.2.1 w.val)
      (hmatch.2.1 w) _ (hδ.2.2 w).1
    have hw := @correctedWordMatch K _ _ n r _ hζ c C w.val (hv w) _ (hδ.2.2 w).1.preserves ho hr
      (topG w) (tg w) (t₂ w) (ms w) (bs w) (μt w) (hμt w) (U w) (hU w) rfl (ϖ w) (hϖ w) _ _ hp l
    dsimp only
    erw [(hu w).1,(hu w).2]
    erw [KPTraceCoverData.linear_letter (r := r) w, KPTraceCoverData.cover_letter μt U hU F w]
    exact hw

end KPTraceCoverData
end Langlands.KazhdanPatterson
