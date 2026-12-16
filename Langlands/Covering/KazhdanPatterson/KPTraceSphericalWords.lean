import Langlands.Covering.KazhdanPatterson.KPTraceWordFactors
import Langlands.Covering.KazhdanPatterson.KPTraceScaledSpherical
import Langlands.Covering.KazhdanPatterson.KPTraceRealizedIsolation

/-! # Matching every outside word on a fixed pair of tensors -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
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

/-- Matching with the elliptic factor and the factor excluding exceptional
powers both kept outside the places where the words act. -/
def MatchingAt (S₀ : Finset (Global.FinitePlace K)) [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (p : ∀ w : V, Measure (Subgroup.center (B w)))
    (ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ) (η₀ : ∀ w : V, Subgroup.center (B w) →* ℂˣ)
    (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, B w → ℂ) : Prop :=
  let g := fun w => centerAverage (m w) (ξ w) (f w)
  let k := fun w => centerAverage (p w) (η₀ w) (u w)
  ∃ R : Finset V, (∀ w : {v // v ∉ S₀}, Sum.inl w.val ∉ R) ∧
    C.TameOutside m p ξ η₀ R f u ∧ (∀ w ∈ R, C.LocalTest w (f w) (u w)) ∧
    (∃ v ∈ S₀, C.LocalMatching R v f g u k) ∧
    ∃ x ∈ S₀, kpTraceExceptionalZero (F := (HeightOneSpectrum.adicAbv K x).Completion)
      K n (g (.inl x))

section Letters
open Langlands.Correspondence Langlands.Unramified CompletionPadic KPSphericalCuspidalFamily
attribute [local instance] CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace
private local instance (v : Global.FinitePlace K) : T2Space (FiniteLocalGL K (r+1) v) :=
  (padicField v).canonicalTopologicalData.generalLinearT2Space (r+1)
private local instance (v : Global.FinitePlace K) : (sphericalHaar (padicField v) r).IsHaarMeasure :=
  sphericalHaar_isHaar (padicField v) r
private theorem linear_letter (w : W) :
    (fun z : Fin (r+2) × Bool => ⇑(kpTraceLinearLetter (w,z))) =
      fun z => kpTraceCornerLetter (standardHeckeElement (padicField w.val) r z.1) z.2 := by
  funext z
  rfl

private theorem cover_letter {ι : Type} {G : ι → Type} [∀ w, Group (G w)] [∀ w, TopologicalSpace (G w)]
    [∀ w, IsTopologicalGroup (G w)] [∀ w, MeasurableSpace (G w)] [∀ w, BorelSpace (G w)]
    [∀ w, SecondCountableTopology (G w)] [∀ w, T2Space (G w)] [∀ w, LocallyCompactSpace (G w)]
    (ν : ∀ w, Measure (G w)) [∀ w, (ν w).IsHaarMeasure]
    (U : ∀ w, OpenSubgroup (G w)) (hU : ∀ w, IsCompact (U w : Set (G w)))
    (F : ∀ w, Fin (r+2) → Hecke.HeckeAlgebra.Corner (ν w) (U w) (hU w)) (w : ι) :
    (fun z : Fin (r+2) × Bool => ⇑(kpTraceWordTest ν U hU F (w,z))) =
      fun z => kpTraceCornerLetter (F w z.1) z.2 := by
  funext z
  rfl
end Letters

/-- The tensor realization supplies the local restrictions. Orbital transfer
for spherical functions then gives matching of every ordered insertion. -/
theorem RealizesTensor.matchingWords [MeasurableSpace (Subgroup.center H)] [MeasurableSpace (Subgroup.center M)]
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {α : Measure ℝ≥0ˣ} {ν : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {b t : ℂ} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ} {ψ : Subgroup.center M →* ℂˣ}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η₀ : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    (h : C.RealizesTensor α ν ρ m p b t χ Ω ψ ξ η₀)
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w, (m w).IsHaarMeasure]
    {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (hmatch : C.MatchingAt S₀ m p ξ η₀ f u) (ho : KPSphericalOrbitalTransferStatement) (hr : 2 ≤ r+1)
    (hv : ∀ w : W, (Sum.inl w.val : V) ∈ kpNumberFieldTamePlaces (K := K) n) :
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
    let a := fun w : W => ⇑(C.traceLocalEquiv w.val)
    (∀ l : List Letter, C.MatchingFactors m p ξ η₀ (kpTraceLinearInsert l f)
      (kpTraceCoverInsert (G := G) μt U hU D F i a l u)) := by
  let := C.topology
  let := C.group
  intro _ _ G S topG tg t₂ sc ms bs μt hμt ϖ hϖ U hU F a
  have lc : ∀ w, LocallyCompactSpace (G w) := fun w => by
    have := LocalFieldTopology.generalLinear_locallyCompactSpace (HeightOneSpectrum.adicAbv K w.val).Completion (r+1)
    exact (S w).locallyCompactSpace
  obtain ⟨R,hR,ht,hs,⟨v,hv',hm⟩,hz⟩ := hmatch
  have hpair := ht.sphericalPair C χ Ω h.1 h.2.2.2.1 h.2.2.2.2.1
  refine C.matchingFactors_of_wordMatch (G := G) μt U hU F a ht hR (h.averages C) hs hv' hm hz ?_ ?_
  · exact fun w => (C.traceLocalHomeomorph w.val (S w)).symm.continuous
  · intro w l
    obtain ⟨ω,η,hε,hunr,hp,hf,hu⟩ := hpair w.val (hR w)
    have hw := @tameWordMatch K _ _ n r _ hζ c C w.val (hv w) ω η hε hunr hp ho hr
      (topG w) (tg w) (t₂ w) (ms w) (bs w) (μt w) (hμt w) (U w) (hU w) rfl (ϖ w) (hϖ w) _ _ hf hu l
    dsimp only
    erw [linear_letter (r := r) w, cover_letter μt U hU F w]
    exact hw

end KPTraceCoverData
end Langlands.KazhdanPatterson
