import Langlands.Covering.KazhdanPatterson.KPGenuineLevelSmoothing
import Langlands.Covering.KazhdanPatterson.KPRankTwoGenuineTrace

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

/-- The normalized compact lift at a tame outside place, as a set of translations. -/
def outsideLevel (w : W) : Set (((σ₀) w).Extension) :=
  (kpLiftOpenSubgroup ((σ₀) w) (C.tameSplit w.val (hv w)) : Set _)

set_option hygiene false in
local notation "j₀" => fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs

variable (hcι : letI := C.topology; ∀ p x, Continuous fun g => kpL2RightAction ν hν (ι p g) x)
  (B : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)

/-- The normalized genuine discrete trace of the compressed operator with
finite tests inside and a mixed Hecke word outside. -/
def genuineLevelTrace (ft : Tests) (l : Words) : ℂ :=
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
    tameScale q l * operatorTrace (kpDiscreteWordOperator (G := G) hν μ j hc U hU f (tameLetters l) ∘L T)

variable [∀ p, T2Space (A p)] [∀ p, LocallyCompactSpace (A p)]
    [∀ p, TotallyDisconnectedSpace (A p)]

/-- Open-level trace class of the smoothing suffices for the genuine realization
used in the mixed moments. -/
theorem isGenuineTrace_genuineLevelTrace
    (hi : ∀ p q, p ≠ q → ∀ g h, Commute (ι p g) (ι q h))
    (ho : ∀ p g w b, Commute (ι p g) ((j₀) w b))
    (hB : letI := C.topology; ∀ p g, Commute B (kpL2BoundedAction hν (ι p g)))
    (ht : letI := C.topology; KPGenuineLevelTraceClass hν C.ε.val j₀ (C.outsideLevel V hv) ι B) :
    C.IsGenuineTrace V hv hν m ι (C.genuineLevelTrace V hv hν m ι hcι B) := by
  unfold IsGenuineTrace
  intro top G S t tg t₂ sc ms bs
  have : ∀ w, LocallyCompactSpace (G w) := fun w => (S w).locallyCompactSpace
  refine ⟨fun _ => Measure.haar, fun _ => inferInstance, ?_⟩
  intro F ϖ q j hc U hU f π P t'
  have he : ∀ p g w, ∀ b ∈ C.outsideLevel V hv w, Commute (ι p g) (j w b) :=
    fun p g w b _ => ho p g w b
  exact ⟨hcι, kpGenuineOutsideCompression hν C.ε.val j (C.outsideLevel V hv) B,
    kpGenuineOutsideCompression_comm hν C.ε.val j (C.outsideLevel V hv) ι B he hB,
    fun ft => ⟨kpGenuineOutsideCompression_tests hν C.ε.val j (C.outsideLevel V hv) ι B he hB m hcι hi ht ft,
      fun _ => rfl⟩⟩

end Langlands.KazhdanPatterson.KPTraceCoverData
