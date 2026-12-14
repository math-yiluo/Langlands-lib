import Langlands.Covering.KazhdanPatterson.KPRankTwoTameWords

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

/-- A common bounded system of pairs on the union of supports, giving
absolutely convergent mixed moments for each test in the family. -/
def TameDiscreteExpansion {A I W : Type} (P : A → Prop) (c : A → I → ℂ)
    (t : A → List (W × ℕ × ℤ) → ℂ) (source : I → W → Pair → Prop)
    (s : Set I) (z : s → W → Pair) : Prop :=
  (∀ i, i ∈ s ↔ ∃ a, P a ∧ c a i ≠ 0) ∧
  (∃ R : W → ℝ, ∀ i w, source i.val w (z i w) ∧ Hermitian (z i w) ∧
    ‖RankTwoMoments.trace (z i w)‖ ≤ R w) ∧
  ∀ a, P a → Summable (fun i : s => c a i.val) ∧
    ∀ l, HasSum (fun i : s => word l (z i) * c a i.val) (t a l)

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
  (V : Finset (Global.FinitePlace K))

local notation "W" => {v // v ∉ V}
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val 0 C.hc C.ρ

/-- The genuine discrete expansion, conditional on the local power action. -/
theorem exists_tameDiscreteExpansion (H : KPRankTwoTamePowerActionStatement)
    (hv : ∀ w : W, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n) :
    let top := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [hfin : IsFiniteMeasure ν],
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
    ∀ (μ : ∀ w, Measure (G w)) [∀ w, (μ w).IsHaarMeasure],
    let F := fun w : W => LocalFieldData.ofInstances (HeightOneSpectrum.adicAbv K w.val).Completion
    let ϖ := fun w : W => (F w).uniformizerUnit
    let q := fun w : W => (F w).residueCardinality
    let j := fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs
    let hc := fun w : W => C.continuous_twisted_orbit w.val (S w) ν hν hfin
    let U := fun w : W => kpLiftOpenSubgroup ((σ₀) w) (S w)
    let hU := fun w : W => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
    let f := fun w : W => kpCoverStandardTest ((σ₀) w) (μ w) (U w) (hU w) (ϖ w)
    let π := kpL2RightAction ν hν
    ∀ {B : Set (Submodule ℂ (Lp ℂ 2 ν))},
    (∀ X ∈ B, IsIrreducibleSubrepresentation π X) →
    B.Pairwise (fun X Y => X ⟂ Y) → (sSup B).topologicalClosure = discretePart π →
    let P := fun T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν => IsTraceClass T ∧ (∀ x, T x ∈ discretePart π) ∧
      (∀ x, T x ∈ kpGenuineL2 ν hν C.ε.val) ∧ (∀ w g, g ∈ U w → ∀ x, π (j w g) (T x) = T x)
    let t := fun (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (l : List (W × ℕ × ℤ)) =>
      tameScale q l * operatorTrace (kpDiscreteWordOperator (G := G) hν μ j hc U hU f (tameLetters l) ∘L T)
    let source := fun X (w : W) => KPOutsidePrincipalEmbedding hζ w.val C.hc C.ρ C.hJ C.s C.hs
      C.ε.val C.ε.property ν hν X
    ∃ (s : Set (Submodule ℂ (Lp ℂ 2 ν))) (z : s → W → Pair),
      (∀ i : s, i.val ∈ B ∧ IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val i.val) ∧
      TameDiscreteExpansion P (kpDiscreteTraceWeight B) t source s z := by
  intro top ν hν hfin G S tg htg t₂ sc ms bs μ hμ F ϖ q j hc U hU f π B hB ho hd P t source
  let s : Set (Submodule ℂ (Lp ℂ 2 ν)) := {X | ∃ T, P T ∧ kpDiscreteTraceWeight B T X ≠ 0}
  let u := fun X (w : W) => C.tameParameter w.val (hv w) hν (μ w) (ϖ w) X
  let R := fun w : W => (∫ g, ‖f w 1 g‖ ∂μ w) / Real.sqrt (q w)
  have hq : ∀ w, 0 < q w := fun w => Nat.zero_lt_of_lt (F w).residueCardinality_gt_one
  have hdis (i : s) : i.val ∈ B ∧ IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val i.val := by
    obtain ⟨T, hT, hn⟩ := i.property
    exact kpDiscreteTraceWeight_support hB hT.2.2.1 hn
  have hpair (i : s) (w : W) : ∃ z, source i.val w z ∧
      RankTwoTameScalars (CompletionPadic.padicField w.val) (u i.val w) (q w) z ∧
      ‖RankTwoMoments.trace z‖ ≤ R w := by
    obtain ⟨T, ⟨hT, hr, hg, hf⟩, hn⟩ := i.property
    obtain ⟨x, hx, hnz, hfix⟩ := kpDiscreteTraceWeight_fixed hν j U hB hg hf hn
    obtain ⟨z, he, hz⟩ := C.exists_tameOutside w.val (hv w) hν (μ w) i.val (hdis i).2
      ⟨x, hx, hnz, hfix w⟩
    refine ⟨z, he, hz H, ?_⟩
    have hb := (C.tameWordTrace V hv hν μ ϖ hB ho hd hT hr hg hf).1 i.val hn w 1
    have heq : standardHeckeScalar (CompletionPadic.padicField w.val) (u i.val w) 1 =
        (Real.sqrt (q w) : ℂ) * RankTwoMoments.trace z := (hz H).2.1
    apply (le_div_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hq w : (0 : ℝ) < q w))).mpr
    rw [mul_comm, ← Real.norm_of_nonneg (Real.sqrt_nonneg (q w)), ← Complex.norm_real,
      ← norm_mul, ← heq]
    exact hb
  choose z hz using hpair
  refine ⟨s, z, hdis, fun _ => Iff.rfl, ⟨R, fun i w =>
    ⟨(hz i w).1, (hz i w).2.1.1, (hz i w).2.2⟩⟩, ?_⟩
  intro T hT
  have hs : Function.support (kpDiscreteTraceWeight B T) ⊆ s := fun _ h => ⟨T, hT, h⟩
  obtain ⟨hT, hr, hg, hf⟩ := hT
  have ht := (C.tameWordTrace V hv hν μ ϖ hB ho hd hT hr hg hf).2
  have hw (l : List (W × ℕ × ℤ)) : HasSum
      (fun i : s => word l (z i) * kpDiscreteTraceWeight B T i.val) (t T l) :=
    hasSum_tameWords (u := u) hq hs (fun i w => (hz i w).2.1) l (ht (tameLetters l))
  exact ⟨by simpa [word] using (hw []).summable, hw⟩

end Langlands.KazhdanPatterson.KPTraceCoverData
