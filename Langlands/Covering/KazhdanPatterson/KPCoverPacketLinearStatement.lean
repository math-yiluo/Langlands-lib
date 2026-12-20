import Langlands.Covering.KazhdanPatterson.KPCoverPacketWordsStatement
import Langlands.Covering.KazhdanPatterson.KPLabelRestrictedActionStatement
import Langlands.Covering.KazhdanPatterson.KPArchTestSquareStatement

/-! # Covering packet words with a linear archimedean test -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6400000

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open KPTraceCoverData Langlands.Automorphic Langlands.Archimedean
open Langlands.UnitaryOccurrence Langlands.HarmonicAnalysis Langlands.TraceFormula.IsotypicTrace

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open scoped Manifold ContDiff
open NormalizedTwoCocycle.Extension (projection)
set_option backward.isDefEq.respectTransparency false

open RankTwoMoments Langlands.TraceFormula.RestrictedTensor
open scoped Classical
open scoped _root_.InnerProductSpace

/-- A common outside word expansion on all the tests of the archimedean
cover. The selected weights are summable and their archimedean factors are
traces of irreducible unitary actions. -/
def KPCoverPacketLinearStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ 2 0),
  letI := C.topology
  letI := C.group
  letI := C.datum.adelicTopology
  haveI := C.datum.adelic_isTopologicalGroup C.levels
  let Γ := kpPureArchimedeanSubgroup C.datum
  let jArch := kpPureArchimedeanInl C.datum
  letI : Fintype (rootsOfUnity n K) := Fintype.ofFinite _
  ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
    (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [hfin : IsFiniteMeasure ν], ν ≠ 0 →
  ∀ Y : Submodule ℂ (Lp ℂ 2 ν), IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val Y →
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
    (_ : ChartedSpace E Γ) (_ : LieGroup 𝓘(ℝ, E) ∞ Γ)
    (_ : T2Space Γ) (_ : LocallyCompactSpace Γ) (_ : SecondCountableTopology Γ),
  ∃ V₀ : Finset (Global.FinitePlace K), ∀ V : Finset (Global.FinitePlace K), V₀ ⊆ V →
  let W := {v // v ∉ V}
  let σ₀ := fun w : W => kpFinitePlaceTwistedCocycle hζ w.val 0 C.hc C.ρ
  ∃ hv : ∀ w : W, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n,
    (∀ w : W, C.tameFixed w.val (hv w) hν Y) ∧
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
    let t := fun (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (l : List (W × ℕ × ℤ)) =>
      tameScale q l * operatorTrace (kpDiscreteWordOperator (G := G) hν μ j hc U hU f (tameLetters l) ∘L T)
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
    ∀ d : Submodule ℂ (Lp ℂ 2 ν) → ℝ, C.TraceCentralLabels ν hν B d →
    let B' := {X ∈ B | HasKPCentralAction ν hν Ω X}
    let R := kpLabelAction hν C.ε.val B' d
    let ρ := fun a => (R a).comp C.traceFiniteMap
    let σ := fun a => (R a).comp Γ.subtype
    let U₀ := kpOutsideLevel C.datum.liftedLevel (Set.range (selected V))
    let ι := fun v : V => C.traceFiniteInclusion v.val
    let τ := fun v : V => kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ
    let G₀ := fun v : V => (τ v).Extension
    ∀ D : ∀ v, LocalSplitData (projection (τ v)),
    letI : ∀ v, TopologicalSpace (G₀ v) := fun v => (D v).topology
    haveI : ∀ v, IsTopologicalGroup (G₀ v) := fun v => (D v).isTopologicalGroup
    haveI : ∀ v, T2Space (G₀ v) := fun v => (D v).t2Space
    haveI : ∀ v, LocallyCompactSpace (G₀ v) := fun v => (D v).locallyCompactSpace
    haveI : ∀ v, TotallyDisconnectedSpace (G₀ v) := fun v => by
      have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
        (HeightOneSpectrum.adicAbv K v.val).Completion 2
      exact (D v).totallyDisconnectedSpace
    letI : ∀ v, MeasurableSpace (G₀ v) := fun _ => borel _
    haveI : ∀ v, BorelSpace (G₀ v) := fun _ => ⟨rfl⟩
    haveI : ∀ v, SecondCountableTopology (G₀ v) := fun v => localSplit_secondCountableTopology _ (D v)
    ∀ (μ₀ : ∀ v, Measure (G₀ v)) [∀ v, (μ₀ v).IsHaarMeasure],
    ∃ (hn : ∀ a g x, ‖ρ a g x‖ = ‖x‖) (hc₀ : ∀ a v x, Continuous fun g => ρ a (ι v g) x)
      (hσ : ∀ a, IsContinuousRepresentation (σ a)),
    ∀ [MeasurableSpace Γ] [BorelSpace Γ] (m : Measure Γ) [m.IsHaarMeasure],
    let Test := ManifoldTestFunction 𝓘(ℝ, E) Γ
    let Z := fun a (s : Test) (k : ∀ v, SchwartzBruhat (G₀ v)) =>
      let L := integratedManifoldTestAction 𝓘(ℝ, E) (σ a) (hσ a) m s
      let T := kpFiniteTests (ρ a) ι μ₀ (hn a) (hc₀ a) k (Finset.univ : Finset V).toList ∘L
        (L ∘L (fixedSpace (ρ a) U₀).starProjection)
      kpLabelExtension hν C.ε.val B' d a T
    ∀ (M : A → V → Type) [∀ i v, AddCommGroup (M i v)] [∀ i v, Module ℂ (M i v)]
      (η : ∀ i v, Representation ℂ (G₀ v) (M i v)) (ha : ∀ i v, IsAdmissible (η i v)),
      (∀ i v, IsKPL2RightTranslationIsotypic ν hν (η i v)
        (kpFinitePlaceTwistedAdelicEmbedding hζ v.val 0 C.hc C.ρ C.hJ C.s C.hs) i.val ∧
          (η i v).IsIrreducible) →
    let coeff := fun (k : ∀ v, SchwartzBruhat (G₀ v)) (i : A) =>
      ∏ v, Character.distribution (μ₀ v) (η i v) (ha i v) (k v)
    ∃ P : A → Test →ₗ[ℂ] ℂ,
      (∀ i, KPManifoldTraceFactor 𝓘(ℝ, E) m (fun s => P i (kpArchTestSquare m jArch C.ε.val s))) ∧
      (∀ i, ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (τ : Γ →* (H →L[ℂ] H)) (ht : IsContinuousRepresentation τ),
        (∀ g x y, ⟪τ g x, τ g y⟫_ℂ = ⟪x, y⟫_ℂ) ∧ IsTopologicallyIrreducible τ ∧
        ∀ b : Test, let L := integratedManifoldTestAction 𝓘(ℝ, E) τ ht m b
                    IsTraceClass L ∧ P i b = operatorTrace L) ∧
      ∀ a b k, let T := Z a b k
               let w := kpDiscreteTraceWeight B T
               let u := fun i : A => if d i.val = a then coeff k i * P i b else 0
               IsTraceClass T ∧ KPDiscreteWordSum z w (t T) ∧
                 KPDiscreteWordFibre z w (z Y) (fun i : A => i.val) ∧
                 (∀ i : A, w i.val = u i) ∧ Summable u

end Langlands.KazhdanPatterson
