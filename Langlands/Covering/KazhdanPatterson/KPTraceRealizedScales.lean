import Langlands.Covering.KazhdanPatterson.KPTraceSelectedRemoval
import Langlands.Covering.KazhdanPatterson.KPTraceSelectedFamily
import Langlands.Covering.KazhdanPatterson.KPFixedCentrePowerFactors

/-! # Choosing scales for free and auxiliary tests in one tensor realization -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory GeneralLinear HarmonicAnalysis HarmonicAnalysis.Distribution
open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity Automorphic
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open scoped NNReal Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open Global KTheory BaseChange JacquetLanglands
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open private KPTraceCoverData.open_units_ker from
  Langlands.Covering.KazhdanPatterson.KPFixedCentrePowerFactors
namespace KPTraceCoverData
open scoped KPTracePlace
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  {v : HeightOneSpectrum (𝓞 K)} (d : C.Component v)
set_option quotPrecheck false
local notation "F" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "G" => GeneralLinear (r+1) F
local notation "D" => C.datum
local notation "B" => ((D).localCocycle (.inl v)).Extension
local notation "T" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "j" => WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "Z" => Subgroup.center (D).cocycle.Extension
local notation "Ωᵥ" => kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "A" => C.tracePlace d

/-- The scales are positive, select the original tests, and still select the
modified pair for every admissible removal. -/
def ScaledPair [MeasurableSpace (Subgroup.center G)] [MeasurableSpace (Subgroup.center B)]
    (m : Measure (Subgroup.center G)) (p : Measure (Subgroup.center B))
    (ξ : Subgroup.center G →* ℂˣ) (η : Subgroup.center B →* ℂˣ) (a b : ℝ≥0)
    (P : Prop) (x : (A).Test) : Prop :=
  0 < a ∧ 0 < b ∧ C.SelectedAt d m p ξ η a b P x ∧
    ∀ U : Set (A).Lin, ∀ h : (A).Removal U, C.SelectedAt d m p ξ η a b False (h.cut x)

/-- Regularity of powers and projections passes to the rescaled factors. -/
theorem selected_regular (a b : ℝ≥0) (x : (A).Test)
    (hf : ∀ g, x.1 g ≠ 0 → IsRegularSemisimple (g ^ n))
    (hu : ∀ y, x.2 y ≠ 0 → IsRegularSemisimple (projection (A).G y)) :
    (∀ g, C.selectedLinear d a x g ≠ 0 → IsRegularSemisimple (g ^ n)) ∧
    (∀ y, C.selectedCover d b x y ≠ 0 → IsRegularSemisimple y.right) := by
  constructor
  · intro g hg
    exact hf g (mul_ne_zero_iff.mp (show (a : ℂ) * x.1 g ≠ 0 from hg)).2
  intro y hy
  have hn : kpTraceProjectedFactor (inl (A).G) (A).ε.val x.2 (j y) ≠ 0 :=
    (mul_ne_zero_iff.mp (show (b : ℂ) * kpTraceProjectedFactor (inl (A).G) (A).ε.val x.2 (j y) ≠ 0 from hy)).2
  obtain ⟨z,hz⟩ := kpTraceProjectedFactor_support _ _ _ _ hn
  have h := hu _ hz
  erw [map_mul,projection_inl,one_mul] at h
  have he : projection (A).G (j y) = y.right :=
    WeilHilbertSymbol.kpTraceTwistedEquiv_right hζ c C.hc C.ρ C.hJ C.s C.hs v y
  rwa [he] at h

local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "Y" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D

/-- Choose the same two scales for all freely varying matches. For a fixed
integral pair choose scales using its own matching measure. -/
def RealizedScalesStatement : Prop :=
  ∀ [MeasurableSpace (Subgroup.center H)] [MeasurableSpace (Subgroup.center M)]
    [ms : ∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [ps : ∀ w : V, MeasurableSpace (Subgroup.center ((Y) w))]
    {α : Measure ℝ≥0ˣ} {ν : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center ((Y) w))}
    {b t : ℂ} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ} {ψ : Subgroup.center M →* ℂˣ}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η : ∀ w : V, Subgroup.center ((Y) w) →* ℂˣ}
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w, (m w).IsHaarMeasure],
    C.RealizesTensor α ν ρ m p b t χ Ω ψ ξ η →
    letI := C.topology
    letI := C.group
    ∀ [∀ w : V, BorelSpace (Subgroup.center ((Y) w))] [∀ w, (p w).IsHaarMeasure],
    let good := @ScaledPair K _ _ n r _ hζ c C v d (ms (.inl v)) (ps (.inl v))
      (m (.inl v)) (p (.inl v)) (ξ (.inl v)) (η (.inl v))
    (∃ a e : ℝ≥0, 0 < a ∧ 0 < e ∧ ∀ x : (A).Test, (A).Matches x → good a e False x) ∧
    ∀ x : (A).Test, (A).IntegralPair x → ∃ a e : ℝ≥0, good a e True x

theorem realizedScales : C.RealizedScalesStatement d := by
  let := C.topology
  let := C.group
  intro _ _ ms ps α ν ρ m p b t χ Ω ψ ξ η _ _ h _ _ good
  let ω : Fˣ →* ℂˣ := (centralIdeleCharacter K χ).toMonoidHom.comp (kpPlaceIdeleInclusion (.inl v))
  have hc : Continuous ω := (centralIdeleCharacter K χ).continuous.comp (continuous_placeInclusion (.inl v))
  have ho := KPTraceCoverData.open_units_ker v ω hc
  let : MeasurableSpace (Subgroup.center G) := ms (.inl v)
  have : BorelSpace (Subgroup.center G) := inferInstanceAs (BorelSpace (Subgroup.center ((L) (.inl v))))
  let m₀ : Measure (Subgroup.center G) := m (.inl v)
  have : m₀.IsHaarMeasure := inferInstanceAs (m (.inl v)).IsHaarMeasure
  constructor
  · obtain ⟨a,e,ha,he,hs⟩ := C.exists_factorScales d m₀ (p (.inl v)) (A).νZ
    have hscale := hs χ Ω h.1 ω (ξ (.inl v)) (η (.inl v)) (fun _ => rfl)
      (h.2.2.2.1 v) (h.2.2.2.2.1 v)
    refine ⟨a,e,ha,he,fun x hx => ⟨ha,he,hscale False x False.elim (hx ω ho),?_⟩⟩
    exact fun _ hU => hscale False (hU.cut x) False.elim (hU.matching x _ _ ω (hx ω ho))
  · intro x hx
    obtain ⟨a,e,ha,he,hs⟩ := C.selectedRemoval d m₀ (p (.inl v)) x hx
    obtain ⟨ht,hr⟩ := hs χ Ω h.1 ω (ξ (.inl v)) (η (.inl v)) (fun _ => rfl) ho
      (h.2.2.2.1 v) (h.2.2.2.2.1 v)
    exact ⟨a,e,ha,he,ht,fun U hU => (hr U hU).1⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
