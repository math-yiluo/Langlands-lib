import Langlands.Covering.KazhdanPatterson.KPCoverBlockTwist
import Langlands.Covering.KazhdanPatterson.KPTameWordTrace

/-! # Diffuseness of covering trace integrals for twisted block models -/
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3200000

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory _root_.MeasureTheory.Measure Langlands.Global NumberField IsDedekindDomain
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Correspondence Langlands.Unramified Langlands.BaseChange
open GeneralLinear.Iwasawa (IsUniformizingElement)
open scoped _root_.InnerProductSpace

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ}
variable {J : Type} [Countable J] {E : J → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
  [∀ i, LocallyCompactSpace (E i)]
  {V : Finset (Global.FinitePlace K)}
  {H : ∀ i, E i → Type*} [∀ i x, NormedAddCommGroup (H i x)]
  [∀ i x, InnerProductSpace ℂ (H i x)] [∀ i x, CompleteSpace (H i x)]

local notation "W" => {v : Global.FinitePlace K // v ∉ V}
local notation "Letter" => W × Fin (r+2) × Bool

/-- Sum over discrete labels of the integrals of word traces, with
operators on both sides of the word. -/
def kpIntertwinedWordSeries {ι : Type*} (μ : ∀ i, Measure (E i))
    (A B : ∀ i x, H i x →L[ℂ] H i x) (Y : ∀ i x, ι → H i x →L[ℂ] H i x)
    (l : List ι) : ℂ :=
  ∑' i, ∫ x, kpIntertwinedWordTrace (A i x) (B i x) (Y i x) l ∂μ i

variable (C : KPTraceCoverData hζ (r+1) c)
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
local notation "F" => fun w : W => (HeightOneSpectrum.adicAbv K w.val).Completion

/-- A family of generated covering representations with fixed input
ranges contributes diffusely at every place outside the exceptional set.
The integrability hypotheses involve only the empty word. -/
theorem KPDiffuseWordExpansion.of_cover_twists (h1 : KPMezoAssumptionOne n (r+1) c)
    (hv : ∀ w : W, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    (e : ∀ w : W, FiniteCompletion K w.val ≃+* (F) w)
    (he : ∀ w, Continuous (e w) ∧ Continuous (e w).symm)
    (ϖ : ∀ w : W, ((F) w)ˣ)
    (hϖ : ∀ w, IsUniformizingElement (ValuativeRel.valuation ((F) w)) (ϖ w))
    (μ : ∀ i, Measure (E i)) [∀ i, (μ i).IsAddHaarMeasure]
    (A B : ∀ i x, H i x →L[ℂ] H i x)
    (T : ∀ i, ∀ w : W, C.CoverBlockTwist w.val (hv w) (E i) (ϖ w)) :
    let G := fun w : W => ((σ₀) w).Extension
    let S := fun w : W => C.tameSplit w.val (hv w)
    let t : ∀ w, TopologicalSpace (G w) := fun w => (S w).topology
    let tg : ∀ w, IsTopologicalGroup (G w) := fun w => (S w).isTopologicalGroup
    let t₂ : ∀ w, T2Space (G w) := fun w => by
      have := LocalFieldTopology.generalLinear_t2Space (HeightOneSpectrum.adicAbv K w.val).Completion (r+1)
      exact (S w).t2Space
    let sc : ∀ w, SecondCountableTopology (G w) := fun w =>
      localSplit_secondCountableTopology ((σ₀) w) (S w)
    let ms : ∀ w, MeasurableSpace (G w) := fun _ => borel _
    let bs : ∀ w, BorelSpace (G w) := fun _ => ⟨rfl⟩
    ∀ (ν : ∀ w, Measure (G w)) [∀ w, (ν w).IsHaarMeasure],
    let U := fun w : W => kpLiftOpenSubgroup ((σ₀) w) (S w)
    let hU := fun w : W => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
    let f := fun w : W => kpCoverStandardTest ((σ₀) w) (ν w) (U w) (hU w) (ϖ w)
    let inv : ∀ w, (ν w).IsInvInvariant := fun w => by
      have := LocalFieldTopology.generalLinear_locallyCompactSpace ((F) w) (r+1)
      have : LocallyCompactSpace (G w) := (S w).locallyCompactSpace
      have : (ν w).IsMulRightInvariant :=
        ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
          (kpCover_modularCharacter ((σ₀) w) (S w) (kpFinitePlace_natCast_ne_zero w.val)) (ν w)
      exact HarishChandraSchwartz.isInvInvariant_of_isMulLeftInvariant_of_isMulRightInvariant (ν w)
    ∀ (π : ∀ i x w, Representation ℂ (G w) (H i x))
      (hπ : ∀ i x w g y z, ⟪π i x w g y, π i x w g z⟫_ℂ = ⟪y,z⟫_ℂ)
      (hc : ∀ i x w y, Continuous fun g => π i x w g y),
    (∀ i w, ∀ᵐ x ∂μ i, (T i w).Generates (hϖ w) x (π i x w)) →
    (∀ i w, ∀ᵐ x ∂μ i, ∀ y, ∀ g ∈ U w, π i x w g (A i x y) = A i x y) →
    (∀ i, ∀ᵐ x ∂μ i, IsTraceClass (B i x ∘L A i x)) →
    (∀ i, Integrable (fun x => operatorTrace (B i x ∘L A i x)) (μ i)) →
    (Summable fun i => ∫ x, ‖operatorTrace (B i x ∘L A i x)‖ ∂μ i) → ∀ w : W,
    let Y := fun (i : J) (x : E i) (a : Letter) =>
      kpUnitaryCornerLetter (G := G a.1) (μ := ν a.1) (U := U a.1) (hU := hU a.1)
        (π i x a.1) (hπ i x a.1) (hc i x a.1) (f a.1 a.2.1) a.2.2
    KPDiffuseWordExpansion V r w (kpIntertwinedWordSeries μ A B Y) := by
  intro G S t tg t₂ sc ms bs ν hν U hU f inv π hπ hc hgen hfix ht hd hs w Y
  have := finitePlace_countable K
  refine of_corner_series (G := G) ν U hU f μ A B π hπ hc
    (fun i x v => (T i v).spectrum x) (fun i v => (T i v).interval) ?_ ?_ ht hd hs w
  · exact fun i => ae_all_iff.mpr (hfix i)
  · intro i
    refine ae_all_iff.mpr fun v => ?_
    filter_upwards [hgen i v] with x hx
    exact hx.scalar h1 (e v) (he v) (hπ i x v) (ν v) (hc i x v)

end Langlands.KazhdanPatterson
