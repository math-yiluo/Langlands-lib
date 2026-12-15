import Langlands.Covering.KazhdanPatterson.KPRankTwoTameExpansion
import Langlands.Covering.KazhdanPatterson.KPTraceSphericalCharacter

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4800000

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open RankTwoMoments KPTraceCoverData

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

/-- Outside pairs can be chosen before fixing a decomposition. Their restriction to
its joint trace support gives a bounded mixed-word expansion. -/
def KPTamePairExpansionStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ 2 0)
    (V : Finset (Global.FinitePlace K)),
  let W := {v // v ∉ V}
  let σ₀ := fun w : W => kpFinitePlaceTwistedCocycle hζ w.val 0 C.hc C.ρ
  ∀ (hv : ∀ w : W, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n),
    let top := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [hfin : IsFiniteMeasure ν],
    let G := fun w : W => (σ₀ w).Extension
    let S := fun w : W => C.tameSplit w.val (hv w)
    let t : ∀ w, TopologicalSpace (G w) := fun w => (S w).topology
    let tg : ∀ w, IsTopologicalGroup (G w) := fun w => (S w).isTopologicalGroup
    let t₂ : ∀ w, T2Space (G w) := fun w => by
      have := LocalFieldTopology.generalLinear_t2Space (HeightOneSpectrum.adicAbv K w.val).Completion 2
      exact (S w).t2Space
    let sc : ∀ w, SecondCountableTopology (G w) := fun w =>
      localSplit_secondCountableTopology (σ₀ w) (S w)
    let ms : ∀ w, MeasurableSpace (G w) := fun _ => borel _
    let bs : ∀ w, BorelSpace (G w) := fun _ => ⟨rfl⟩
    ∀ (μ : ∀ w, Measure (G w)) [∀ w, (μ w).IsHaarMeasure],
    let F := fun w : W => LocalFieldData.ofInstances (HeightOneSpectrum.adicAbv K w.val).Completion
    let ϖ := fun w : W => (F w).uniformizerUnit
    let q := fun w : W => (F w).residueCardinality
    let j := fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs
    let hc := fun w : W => C.continuous_twisted_orbit w.val (S w) ν hν hfin
    let U := fun w : W => kpLiftOpenSubgroup (σ₀ w) (S w)
    let hU := fun w : W => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
    let f := fun w : W => kpCoverStandardTest (σ₀ w) (μ w) (U w) (hU w) (ϖ w)
    let π := kpL2RightAction ν hν
    let source := fun X (w : W) => KPOutsidePrincipalEmbedding hζ w.val C.hc C.ρ C.hJ C.s C.hs
      C.ε.val C.ε.property ν hν X
    let u := fun X (w : W) => C.tameParameter w.val (hv w) hν (μ w) (ϖ w) X
    let good := fun X => IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X ∧
      ∀ w : W, C.tameFixed w.val (hv w) hν X
    let realizes := fun z : Submodule ℂ (Lp ℂ 2 ν) → W → Pair =>
      ∀ X, good X → ∀ w, source X w (z X w) ∧
        RankTwoTameScalars (CompletionPadic.padicField w.val) (u X w) (q w) (z X w)
    (∃ z, realizes z) ∧ ∀ z, realizes z →
    ∀ {B : Set (Submodule ℂ (Lp ℂ 2 ν))},
    (∀ X ∈ B, IsIrreducibleSubrepresentation π X) →
    B.Pairwise (fun X Y => X ⟂ Y) → (sSup B).topologicalClosure = discretePart π →
    let P := fun T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν => IsTraceClass T ∧ (∀ x, T x ∈ discretePart π) ∧
      (∀ x, T x ∈ kpGenuineL2 ν hν C.ε.val) ∧ (∀ w g, g ∈ U w → ∀ x, π (j w g) (T x) = T x)
    let t := fun (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (l : List (W × ℕ × ℤ)) =>
      tameScale q l * operatorTrace (kpDiscreteWordOperator (G := G) hν μ j hc U hU f (tameLetters l) ∘L T)
    let s := {X | ∃ T, P T ∧ kpDiscreteTraceWeight B T X ≠ 0}
    (∀ i : s, i.val ∈ B ∧ good i.val) ∧
      TameDiscreteExpansion P (kpDiscreteTraceWeight B) t source s (fun i => z i.val)

end Langlands.KazhdanPatterson
