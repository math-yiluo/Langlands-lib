import Langlands.Covering.KazhdanPatterson.KPTameTupleLift
import Langlands.Covering.KazhdanPatterson.KPTameLiftScalars
import Langlands.Covering.KazhdanPatterson.KPSupportedWordComparison

/-! # The covering discrete contribution to the word comparison -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3200000

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory _root_.MeasureTheory.Measure Langlands.Global NumberField IsDedekindDomain
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Correspondence Langlands.Unramified Langlands.BaseChange
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)
open Langlands.Automorphic Langlands.TraceFormula Filter
open GeneralLinear.Iwasawa (IsUniformizingElement)

/-- One finite set suffices for the tame splittings and a choice of uniformizers
whose standard cosets generate at all remaining places. -/
theorem exists_kpTameOutside (K : Type) [Field K] [NumberField K] (n r : ℕ) [NeZero n] :
    ∃ V₀ : Finset (Global.FinitePlace K), ∀ V : Finset (Global.FinitePlace K), V₀ ⊆ V →
      (∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
        kpNumberFieldTamePlaces (K := K) n) ∧
      ∃ ϖ : ∀ w : {v // v ∉ V}, (HeightOneSpectrum.adicAbv K w.val).Completionˣ,
        (∀ w : {v // v ∉ V}, IsUniformizingElement (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K w.val).Completion) (ϖ w)) ∧
        (∀ w : {v // v ∉ V}, HasKPStandardGenerators (HeightOneSpectrum.adicAbv K w.val).Completion r (ϖ w)) := by
  classical
  have ht : ∀ᶠ p : HeightOneSpectrum (𝓞 K) in cofinite,
      (Sum.inl p : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n :=
    Sum.inl_injective.tendsto_cofinite.eventually (eventually_kpNumberFieldTamePlaces (K := K) n)
  refine ⟨(eventually_cofinite.mp ht).toFinset, fun V hV => ⟨?_, ?_⟩⟩
  · intro w
    by_contra h
    exact w.property (hV (((eventually_cofinite.mp ht).mem_toFinset).mpr h))
  · have hh (w : {v // v ∉ V}) : ∃ ϖ : (HeightOneSpectrum.adicAbv K w.val).Completionˣ,
        IsUniformizingElement (ValuativeRel.valuation _) ϖ ∧
          HasKPStandardGenerators (HeightOneSpectrum.adicAbv K w.val).Completion r ϖ := by
      have : CharZero (HeightOneSpectrum.adicAbv K w.val).Completion :=
        charZero_of_injective_algebraMap (algebraMap K (HeightOneSpectrum.adicAbv K w.val).Completion).injective
      exact exists_kpStandardGenerators (HeightOneSpectrum.adicAbv K w.val).Completion r
    exact ⟨fun w => (hh w).choose, fun w => (hh w).choose_spec.1, fun w => (hh w).choose_spec.2⟩

variable [CompactSpace (AdeleQuotient K)]
variable (e : ∀ w : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
  (V : Finset (Global.FinitePlace K))

local notation "W" => {v // v ∉ V}
local notation "I" => KPSphericalCuspidalFamily n r e V
local notation "P" => (W → Eigenvalues (r + 1))
local notation "A" => PositiveRankCuspidalClass K
local notation "Word" => List (W × Fin (r + 2) × Bool)
local notation "ev" => KPSphericalCuspidalFamily.heckeLetters

namespace KPSphericalCuspidalFamily

variable {e V} {X J : Type}

/-- A trace on good-place words with the correct lift fibres on its support. -/
def CoverWordSpectrum (L : I → X → Prop) (b : X → ℂ) (u : X → P) (s : Word → ℂ) : Prop :=
  (∀ w : W, ∀ j : Fin (r+2), ∃ M : ℝ, ∀ x, b x ≠ 0 →
    ‖standardHeckeScalar (CompletionPadic.padicField w.val) (u x w) j‖ ≤ M) ∧
  (∀ l : Word, HasSum (fun x => b x * (l.map (ev (u x))).prod) (s l)) ∧
  ∀ x, b x ≠ 0 → ∀ i, L i x ↔ u x = i.parameters

omit [NeZero n] in
/-- The remaining inputs to the word comparison concern the linear classes
and signed proper isobaric terms. -/
theorem CoverWordSpectrum.compare {L : I → X → Prop} {b : X → ℂ} {u : X → P} {s : Word → ℂ}
    (h : CoverWordSpectrum L b u s) (a : A → ℂ) (q : J → ℂ) (v : A → P) (z : J → P)
    (ha : ∀ w : W, ∀ j : Fin (r+2), ∃ M : ℝ, ∀ x, a x ≠ 0 →
      ‖standardHeckeScalar (CompletionPadic.padicField w.val) (v x w) j‖ ≤ M)
    (hq : ∀ w : W, ∀ j : Fin (r+2), ∃ M : ℝ, ∀ x, q x ≠ 0 →
      ‖standardHeckeScalar (CompletionPadic.padicField w.val) (z x w) j‖ ≤ M)
    (hs : ∀ l : Word, ∃ t : ℂ, HasSum (fun x => a x * (l.map (ev (v x))).prod) t ∧
      HasSum (fun x => q x * (l.map (ev (z x))).prod) (t - s l))
    (hi : ∀ i : I, a i.cusp ≠ 0 → v i.cusp = i.parameters)
    (hv : ∀ x, a x ≠ 0 → KPHasIsobaricParameters (V := V) (IsobaricData.ofCuspidal x) (v x))
    (hz : ∀ x, q x ≠ 0 → ∃ k, k ≠ 1 ∧ ∃ f : Fin k → A, KPIsobaricBlockProduct (V := V) f (z x)) :
    SupportedWordComparison L b a q (Sum.elim u (Sum.elim v z)) := by
  refine ⟨?_, ?_, h.2.2, hi, hv, hz⟩
  · intro w j
    obtain ⟨M, hM⟩ := h.1 w j
    obtain ⟨N, hN⟩ := ha w j
    obtain ⟨R, hR⟩ := hq w j
    refine ⟨max M (max N R), ?_⟩
    rintro (x | (x | x)) hx
    · exact (hM x hx).trans (le_max_left _ _)
    · exact (hN x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hR x hx).trans ((le_max_right _ _).trans (le_max_right _ _))
  · intro l
    obtain ⟨t, ht⟩ := hs l
    exact ⟨s l, t, h.2.1 l, ht⟩

end KPSphericalCuspidalFamily

namespace KPTraceCoverData

local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
local notation "F₀" => fun w : W => (HeightOneSpectrum.adicAbv K w.val).Completion

/-- For any genuine discrete trace class operator with image fixed at the outside
levels, lift fibres on its trace support are exactly the prescribed parameters. -/
theorem tameDiscreteSpectrum (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (hv : ∀ w : W, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n) :
    let top := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [hfin : IsFiniteMeasure ν],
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
    ∀ (μ : ∀ w, Measure (G w)) [∀ w, (μ w).IsHaarMeasure]
      (ϖ : ∀ w : W, (HeightOneSpectrum.adicAbv K w.val).Completionˣ),
    (∀ w, IsUniformizingElement (ValuativeRel.valuation ((F₀) w)) (ϖ w)) →
    (∀ w, HasKPStandardGenerators ((F₀) w) r (ϖ w)) →
    let j := fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val c C.hc C.ρ C.hJ C.s C.hs
    let hc := fun w : W => C.continuous_twisted_orbit w.val (S w) ν hν hfin
    let U := fun w : W => kpLiftOpenSubgroup ((σ₀) w) (S w)
    let hU := fun w : W => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
    let f := fun w : W => kpCoverStandardTest ((σ₀) w) (μ w) (U w) (hU w) (ϖ w)
    let π := kpL2RightAction ν hν
    ∀ {B : Set (Submodule ℂ (Lp ℂ 2 ν))},
    (∀ X ∈ B, IsIrreducibleSubrepresentation π X) →
    B.Pairwise (fun X Y => X ⟂ Y) → (sSup B).topologicalClosure = discretePart π →
    ∀ {T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν}, IsTraceClass T → (∀ x, T x ∈ discretePart π) →
    (∀ x, T x ∈ kpGenuineL2 ν hν C.ε.val) →
    (∀ w g, g ∈ U w → ∀ x, π (j w g) (T x) = T x) →
    let u := fun X (w : W) => C.tameParameter w.val (hv w) hν (μ w) (ϖ w) X
    KPSphericalCuspidalFamily.CoverWordSpectrum (fun (i : I) X =>
      X ∈ B ∧ IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X ∧
        ∀ v ∉ V, IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property e ν hν i.val.1 X)
      (kpDiscreteTraceWeight B T) u
      (fun l => operatorTrace (kpDiscreteWordOperator (G := G) hν μ j hc U hU f l ∘L T)) := by
  intro top ν hν hfin G S t tg t₂ sc ms bs μ hμ ϖ hϖ hgen j hc U hU f π B hB ho hd T hT hrange hg hfix u
  obtain ⟨hb, hs⟩ := C.tameWordTrace V hv hν μ ϖ hB ho hd hT hrange hg hfix
  refine ⟨fun w i => ⟨_, fun X hX => hb X hX w i⟩, hs,
    C.tameTraceWeight_parameters e V hr h1 hv hν μ ϖ hϖ hgen ?_ hB hg hfix⟩
  intro i w
  apply (C.hasTameLiftParameter_iff_scalars w.val (hv w) e hr h1 (μ w) (ϖ w) i.val.1 (i.parameters w)).mp
  exact C.hasTameLiftParameter_cuspidal e (h1 (r+1) (Nat.succ_lt_succ hr) le_rfl).2
    i w (hv w) (he w.val) (μ w) (ϖ w) (hϖ w)

end KPTraceCoverData
end Langlands.KazhdanPatterson
