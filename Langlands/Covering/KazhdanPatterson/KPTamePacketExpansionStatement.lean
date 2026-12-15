import Langlands.Covering.KazhdanPatterson.KPRankTwoTameExpansion
import Langlands.Covering.KazhdanPatterson.KPTraceSphericalCharacter
import Langlands.Covering.KazhdanPatterson.KPSignedPacketMomentStatement
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSpan

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4800000

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open RankTwoMoments KPTraceCoverData

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open NormalizedTwoCocycle.Extension (projection)
open Langlands.Automorphic

/-- Select the prescribed packet in the tame word expansion. The orthogonal
family inside it is arbitrary and the test may have zero weight there. -/
def KPTamePacketExpansionStatement : Prop :=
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
    let P := fun T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν => IsTraceClass T ∧ (∀ x, T x ∈ discretePart π) ∧
      (∀ x, T x ∈ kpGenuineL2 ν hν C.ε.val) ∧ (∀ w g, g ∈ U w → ∀ x, π (j w g) (T x) = T x)
    let t := fun (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (l : List (W × ℕ × ℤ)) =>
      tameScale q l * operatorTrace (kpDiscreteWordOperator (G := G) hν μ j hc U hU f (tameLetters l) ∘L T)
    ∀ (Y : Submodule ℂ (Lp ℂ 2 ν)), IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val Y →
    (∀ w : W, C.tameFixed w.val (hv w) hν Y) →
    let common := fun (X : Submodule ℂ (Lp ℂ 2 ν)) (w : W) =>
      ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℂ E) (τ : Representation ℂ (G w) E)
        (D : LocalSplitData (projection (σ₀ w))),
        @IsHomeomorph _ _ _ D.topology
          ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs).trans
            (kpFinitePlaceTwistedCoverEquiv hζ w.val 0 C.hc C.ρ).symm) ∧
        τ.IsIrreducible ∧ (letI := D.topology; IsAdmissible τ) ∧
        IsKPL2RightTranslationIsotypic ν hν τ (j w) Y ∧ IsKPL2RightTranslationIsotypic ν hν τ (j w) X
    ∃ z : Submodule ℂ (Lp ℂ 2 ν) → W → Pair, (∀ w, Hermitian (z Y w)) ∧
    ∀ Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ,
    let packet := {X | IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X ∧
      HasKPCentralAction ν hν Ω X ∧ ∀ w, common X w}
    ∀ A : Set (Submodule ℂ (Lp ℂ 2 ν)), A ⊆ packet → A.Pairwise (fun X Z => X ⟂ Z) →
      (∀ X ∈ packet, X ≤ (sSup A).topologicalClosure) →
    ∃ B : Set (Submodule ℂ (Lp ℂ 2 ν)), A ⊆ B ∧ (∀ X ∈ B, IsIrreducibleSubrepresentation π X) ∧
      B.Pairwise (fun X Z => X ⟂ Z) ∧ (sSup B).topologicalClosure = discretePart π ∧
      ∀ T, P T → (∀ x, T x ∈ kpCentralEigenspace hν Ω) →
        KPDiscreteWordSum z (kpDiscreteTraceWeight B T) (t T) ∧
        KPDiscreteWordFibre z (kpDiscreteTraceWeight B T) (z Y) (fun i : A => i.val)

end Langlands.KazhdanPatterson
