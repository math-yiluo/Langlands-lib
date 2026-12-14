import Langlands.Covering.KazhdanPatterson.KPRankTwoTameExpansion
import Langlands.Covering.KazhdanPatterson.KPDiscreteTestProduct

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 6400000

namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory _root_.MeasureTheory.Measure Langlands.Global NumberField IsDedekindDomain
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Correspondence Langlands.Unramified Langlands.BaseChange
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open RankTwoMoments
variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
  (V : Finset (Global.FinitePlace K))

local notation "W" => {v // v ∉ V}
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val 0 C.hc C.ρ

open Langlands.HarmonicAnalysis

variable (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n)
  {ν : letI := C.topology; Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hν : letI := C.topology; IsKPQuotientRightInvariant C.datum C.rationalLift ν)
  [hfin : letI := C.topology; IsFiniteMeasure ν]
  {A : V → Type} [∀ p, Group (A p)] [∀ p, TopologicalSpace (A p)]
  [∀ p, IsTopologicalGroup (A p)] [∀ p, MeasurableSpace (A p)] [∀ p, BorelSpace (A p)]
  [∀ p, SecondCountableTopology (A p)] (m : ∀ p, Measure (A p)) [∀ p, (m p).IsHaarMeasure]
  (ι : ∀ p, A p →* C.datum.cocycle.Extension)

local notation "Tests" => ∀ p, SchwartzBruhat (A p)
local notation "Words" => List (W × ℕ × ℤ)

open scoped Classical

/-- Operator realization of the genuine terms. The finite tests act after
a fixed commuting operator. The outside tests are normalized mixed words. -/
def IsGenuineTrace (T : (Tests) → Words → ℂ) : Prop :=
    let _top := C.topology
    let G := fun w : W => ((σ₀) w).Extension
    let S := fun w : W => C.tameSplit w.val (hv w)
    let t : ∀ w, TopologicalSpace (G w) := fun w => (S w).topology
    let tg : ∀ w, IsTopologicalGroup (G w) := fun w => (S w).isTopologicalGroup
    let t₂ : ∀ w, T2Space (G w) := fun w => by
      have := LocalFieldTopology.generalLinear_t2Space (HeightOneSpectrum.adicAbv K w.val).Completion 2
      exact (S w).t2Space
    let sc : ∀ w, SecondCountableTopology (G w) := fun w =>
      localSplit_secondCountableTopology ((σ₀) w) (S w)
    let ms : ∀ w, MeasurableSpace (G w) := fun _ => borel _
    let bs : ∀ w, BorelSpace (G w) := fun _ => ⟨rfl⟩
    ∃ (μ : ∀ w, Measure (G w)) (_ : ∀ w, (μ w).IsHaarMeasure),
    let F := fun w : W => LocalFieldData.ofInstances (HeightOneSpectrum.adicAbv K w.val).Completion
    let ϖ := fun w : W => (F w).uniformizerUnit
    let q := fun w : W => (F w).residueCardinality
    let j := fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs
    let hc := fun w : W => C.continuous_twisted_orbit w.val (S w) ν hν hfin
    let U := fun w : W => kpLiftOpenSubgroup ((σ₀) w) (S w)
    let hU := fun w : W => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
    let f := fun w : W => kpCoverStandardTest ((σ₀) w) (μ w) (U w) (hU w) (ϖ w)
    let π := kpL2RightAction ν hν
    let P := fun T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν => IsTraceClass T ∧ (∀ x, T x ∈ discretePart π) ∧
      (∀ x, T x ∈ kpGenuineL2 ν hν C.ε.val) ∧ (∀ w g, g ∈ U w → ∀ x, π (j w g) (T x) = T x)
    let t := fun (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (l : List (W × ℕ × ℤ)) =>
      tameScale q l * operatorTrace (kpDiscreteWordOperator (G := G) hν μ j hc U hU f (tameLetters l) ∘L T)
    ∃ (hcι : ∀ p x, Continuous fun g => π (ι p g) x) (L : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν),
      (∀ p g x, L (π (ι p g) x) = π (ι p g) (L x)) ∧ ∀ ft,
      let B := kpDiscreteTestProduct (G := A) hν m ι hcι L ft
      P B ∧ ∀ l, T ft l = t B l


variable [∀ p, T2Space (A p)] [∀ p, LocallyCompactSpace (A p)]
    [∀ p, TotallyDisconnectedSpace (A p)]

/-- The subspaces, outside parameters and trace bounds are chosen before
supplying any of the finite isotypic models. -/
theorem exists_genuineMoments (H : KPRankTwoTamePowerActionStatement)
    (hcomm : ∀ p q, p ≠ q → ∀ g h, Commute (ι p g) (ι q h))
    {T : (Tests) → Words → ℂ} (ht : C.IsGenuineTrace V hv hν m ι T) :
    let _top := C.topology
    ∃ (I : Type) (X : I → Submodule ℂ (Lp ℂ 2 ν)) (z : I → W → Pair) (R : W → ℝ),
      (∀ i, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val (X i)) ∧
      (∀ i w, KPOutsidePrincipalEmbedding hζ w.val C.hc C.ρ C.hJ C.s C.hs
        C.ε.val C.ε.property ν hν (X i) (z i w) ∧ Hermitian (z i w) ∧
        ‖RankTwoMoments.trace (z i w)‖ ≤ R w) ∧
      ∀ (U : I → V → Type) (_ : ∀ i p, AddCommGroup (U i p)) (_ : ∀ i p, Module ℂ (U i p))
        (ρ : ∀ i p, Representation ℂ (A p) (U i p)) (hρ : ∀ i p, IsAdmissible (ρ i p)),
        (∀ i p, IsKPL2RightTranslationIsotypic ν hν (ρ i p) (ι p) (X i) ∧
          (ρ i p).IsIrreducible) →
        ∃ a : I → ℂ, ∀ ft : Tests,
          let c := fun i => a i * ∏ p, Character.distribution (m p) (ρ i p) (hρ i p) (ft p)
          Summable c ∧ ∀ l, HasSum (fun i => word l (z i) * c i) (T ft l) := by
  intro top
  obtain ⟨μ, hμ, hcι, L, hL, hB⟩ := ht
  obtain ⟨B, hirr, ho, hd⟩ := exists_orthogonal_irreducible_family (kpL2RightAction ν hν)
    (fun g x => (kpL2RightTranslate ν hν g).norm_map x)
  obtain ⟨s, z, hs, _, ⟨R, hz⟩, hex⟩ := C.exists_tameDiscreteExpansion V H hv hν μ hirr ho hd
  refine ⟨s, Subtype.val, z, R, fun i => (hs i).2, hz, ?_⟩
  intro U add mod ρ hρ hi
  have hf (i : s) := exists_kpDiscreteTraceWeight_factor (G := A) (ρ := ρ i) hν m ι hcι
    hirr (hs i).1 (hρ i) (fun p => (hi i p).2) (fun p => (hi i p).1) hcomm L hL
    (fun ft => (hB ft).1.1)
  choose a ha using hf
  refine ⟨a, fun ft => ?_⟩
  dsimp only
  simp_rw [← fun i => ha i ft]
  obtain ⟨h, he⟩ := hex _ (hB ft).1
  refine ⟨h, fun l => ?_⟩
  rw [(hB ft).2 l]
  exact he l

end Langlands.KazhdanPatterson.KPTraceCoverData
