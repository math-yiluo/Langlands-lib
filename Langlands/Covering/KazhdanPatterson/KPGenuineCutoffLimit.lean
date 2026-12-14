import Langlands.Automorphic.GroupSchemeQuotientL2CompactPart
import Langlands.Covering.KazhdanPatterson.KPGenuineCutoffTrace
import Langlands.Covering.KazhdanPatterson.KPRankTwoGenuineLevelTrace
import Mathlib.MeasureTheory.Function.UniformIntegrable

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 6400000

open MeasureTheory Filter Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis.OperatorIdeals
open scoped Topology

namespace Langlands.KazhdanPatterson

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
  {α : Type*} {l : Filter α} {D : α → Set X} (hD : ∀ i, MeasurableSet (D i))
  (hνD : Tendsto (fun i => ν (D i)ᶜ) l (𝓝 0))

include hνD in
theorem kpIndicator_stronglyTendsTo :
    StronglyTendsTo (fun i => quotientL2Indicator (ν := ν) (hD i)) l 1 := by
  intro x
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := (Lp.memLp (-x)).eLpNorm_indicator_le (by norm_num) (by norm_num) hε
  filter_upwards [hνD.eventually (gt_mem_nhds hδ)] with i hi
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
    (hd (D i)ᶜ (hD i).compl.nullMeasurableSet (le_of_lt hi))
  filter_upwards [quotientL2Indicator_ae (hD i) x, Lp.coeFn_neg x] with y hy hn
  change (quotientL2Indicator (hD i) x) y - x y = _
  by_cases h : y ∈ D i
  · simp [hy, h]
  · rw [hy, Set.indicator_of_notMem h, Set.indicator_of_mem (show y ∈ (D i)ᶜ from h), hn, zero_sub]
    rfl

include hνD in
theorem kpIndicator_trace_tendsto (A : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (ha : IsTraceClass A) :
    Tendsto (fun i => operatorTrace (quotientL2Indicator (hD i) ∘L A)) l (𝓝 (operatorTrace A)) := by
  have hd : ∀ i, ‖quotientL2Indicator (ν := ν) (hD i)‖ ≤ 1 := by
    intro i
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [quotientL2Indicator_ae (hD i) x] with y hy
    rw [hy]
    by_cases h : y ∈ D i <;> simp [h]
  exact operatorTrace_comp_tendsto_of_strong A ha zero_le_one (Eventually.of_forall hd)
    (kpIndicator_stronglyTendsTo hD hνD)

end Langlands.KazhdanPatterson
namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory _root_.MeasureTheory.Measure Langlands.Global NumberField IsDedekindDomain
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Correspondence Langlands.Unramified Langlands.BaseChange
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open RankTwoMoments
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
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

set_option hygiene false in
local notation "j₀" => fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs

variable (hcι : letI := C.topology; ∀ p x, Continuous fun g => kpL2RightAction ν hν (ι p g) x)
  (B : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)

/-- The genuine trace with multiplication by the indicator of a measurable
part of the automorphic quotient after the outside operators. -/
def genuineCutoffTrace (ft : Tests) (l : Words)
    {D : Set (KPAutomorphicQuotient C.datum C.rationalLift)}
    (hD : letI := C.topology; MeasurableSet D) : ℂ :=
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
    let lc : ∀ w, LocallyCompactSpace (G w) := fun w => (S w).locallyCompactSpace
    let μ : ∀ w, Measure (G w) := fun _ => Measure.haar
    let F := fun w : W => LocalFieldData.ofInstances (HeightOneSpectrum.adicAbv K w.val).Completion
    let ϖ := fun w : W => (F w).uniformizerUnit
    let q := fun w : W => (F w).residueCardinality
    let j := fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs
    let hc := fun w : W => C.continuous_twisted_orbit w.val (S w) ν hν hfin
    let U := fun w : W => kpLiftOpenSubgroup ((σ₀) w) (S w)
    let hU := fun w : W => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
    let f := fun w : W => kpCoverStandardTest ((σ₀) w) (μ w) (U w) (hU w) (ϖ w)
    let L := kpGenuineOutsideCompression hν C.ε.val j (C.outsideLevel V hv) B
    let T := kpDiscreteTestProduct (G := A) hν m ι hcι L ft
    tameScale q l * operatorTrace (quotientL2Indicator hD ∘L kpDiscreteWordOperator (G := G) hν μ j hc U hU f (tameLetters l) ∘L T)

variable [∀ p, T2Space (A p)] [∀ p, LocallyCompactSpace (A p)]
    [∀ p, TotallyDisconnectedSpace (A p)]

theorem genuineCutoffTrace_tendsto
    (hi : ∀ p q, p ≠ q → ∀ g h, Commute (ι p g) (ι q h))
    (ho : ∀ p g w b, Commute (ι p g) ((j₀) w b))
    (hB : letI := C.topology; ∀ p g, Commute B (kpL2BoundedAction hν (ι p g)))
    (ht : letI := C.topology; KPGenuineLevelTraceClass hν C.ε.val j₀ (C.outsideLevel V hv) ι B)
    (ft : Tests) (word : Words) {α : Type*} {l : Filter α}
    {D : α → Set (KPAutomorphicQuotient C.datum C.rationalLift)}
    (hD : letI := C.topology; ∀ i, MeasurableSet (D i))
    (hνD : letI := C.topology; Tendsto (fun i => ν (D i)ᶜ) l (𝓝 0)) :
    Tendsto (fun i => C.genuineCutoffTrace V hv hν m ι hcι B ft word (hD i)) l
      (𝓝 (C.genuineLevelTrace V hv hν m ι hcι B ft word)) := by
  let := C.topology
  have he : ∀ p g w, ∀ b ∈ C.outsideLevel V hv w, Commute (ι p g) ((j₀) w b) :=
    fun p g w b _ => ho p g w b
  have htc := (kpGenuineOutsideCompression_tests hν C.ε.val j₀ (C.outsideLevel V hv) ι B
    he hB m hcι hi ht ft).1
  unfold genuineCutoffTrace genuineLevelTrace
  apply Tendsto.const_mul
  exact kpIndicator_trace_tendsto hD hνD _ (isTraceClass_postcomp _ _ htc)

end Langlands.KazhdanPatterson.KPTraceCoverData
