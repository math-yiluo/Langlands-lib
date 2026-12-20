import Langlands.Covering.KazhdanPatterson.KPRankTwoRestrictedCutoffStatement
import Langlands.Covering.KazhdanPatterson.KPArchRegularPacketStatement
import Langlands.Representation.Archimedean.HarishChandraCharacterEigendistribution

set_option Elab.async false
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 8192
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

open Langlands.Automorphic.DiscreteHeckeIsolation
open NormalizedTwoCocycle.Extension (inl)
open _root_.MeasureTheory.Measure

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.AdelicGroupPoints
open scoped NNReal
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

open Filter Langlands.Global.RestrictionSplitCentre
open scoped _root_.Topology

open Langlands.TraceFormula Langlands.Global.ArchimedeanGL ArchimedeanUnitary

private local instance (K : Type) [Field K] [NumberField K] : MeasurableSpace (InfiniteAdelicGL K 2) :=
  ArchimedeanGL.borelMeasurableSpace K 2
private local instance (K : Type) [Field K] [NumberField K] : BorelSpace (InfiniteAdelicGL K 2) :=
  ArchimedeanGL.borelMeasurableSpace_borelSpace K 2
open Langlands.Geometry.Manifold Langlands.TraceFormula Langlands.Global.ArchimedeanGL
open KPArchRadial JacquetLanglands

/-- A comparison of truncated traces for linear tests on the regular locus,
with absolute character identities at infinity on contributing summands. -/
def KPRankTwoRegularCutoffStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (c : ℝ), KPOrdinaryHaarScale K c → ∀
    (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ 2 0),
  letI := C.topology
  letI := C.group
  letI := C.datum.adelicTopology
  haveI := C.datum.adelic_isTopologicalGroup C.levels
  let Γ := kpPureArchimedeanSubgroup C.datum
  let p := kpPureArchimedeanProjection C.datum
  let jArch := kpPureArchimedeanInl C.datum
  let UArch := (infiniteAdelicGLRealReductive K 2).maximalCompact.comap p
  letI : Fintype (rootsOfUnity n K) := Fintype.ofFinite _
  ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
    (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [hfin : IsFiniteMeasure ν], ν ≠ 0 →
  ∀ Y : Submodule ℂ (Lp ℂ 2 ν), IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val Y →
  ∀ (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ), Continuous Ω →
    (∀ z : Subgroup.center C.datum.cocycle.Extension,
      z.val ∈ kpAutomorphicSubgroup C.datum C.rationalLift → Ω z = 1) →
    HasKPCentralAction ν hν Ω Y →
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E Γ] [LieGroup 𝓘(ℝ, E) ∞ Γ] [T2Space Γ] [LocallyCompactSpace Γ]
    [SecondCountableTopology Γ],
  ∃ V₀ : Finset (Global.FinitePlace K), ∀ V : Finset (Global.FinitePlace K), V₀ ⊆ V →
  let W := {v // v ∉ V}
  let σ₀ := fun w : W => kpFinitePlaceTwistedCocycle hζ w.val 0 C.hc C.ρ
  ∀ hv : ∀ w : W, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n,
    (∀ w : W, C.tameFixed w.val (hv w) hν Y) →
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
    ∀ (μw : ∀ w, Measure (G w)) [∀ w, (μw w).IsHaarMeasure],
    let F := fun w : W => LocalFieldData.ofInstances (HeightOneSpectrum.adicAbv K w.val).Completion
    let ϖ := fun w : W => (F w).uniformizerUnit
    let q := fun w : W => (F w).residueCardinality
    let j := fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs
    let hc := fun w : W => C.continuous_twisted_orbit w.val (S w) ν hν hfin
    let U := fun w : W => kpLiftOpenSubgroup (σ₀ w) (S w)
    let hU := fun w : W => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
    let f := fun w : W => kpCoverStandardTest (σ₀ w) (μw w) (U w) (hU w) (ϖ w)
    let π := kpL2RightAction ν hν
    let Words := List (W × ℕ × ℤ)
    let t := fun (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (l : Words)
      {D : Set (KPAutomorphicQuotient C.datum C.rationalLift)} (hD : MeasurableSet D) =>
      tameScale q l * operatorTrace (quotientL2Indicator hD ∘L
        kpDiscreteWordOperator (G := G) hν μw j hc U hU f (tameLetters l) ∘L T)
    ∀ B : Set (Submodule ℂ (Lp ℂ 2 ν)), Y ∈ B → (∀ X ∈ B, IsIrreducibleSubrepresentation π X) →
      B.Pairwise (fun X Z => X ⟂ Z) → (sSup B).topologicalClosure = discretePart π →
    ∃ d : Submodule ℂ (Lp ℂ 2 ν) → ℝ, C.TraceCentralLabels ν hν B d ∧
    (∃ (F' : Type) (_ : NormedAddCommGroup F') (_ : NormedSpace ℝ F') (_ : FiniteDimensional ℝ F')
      (_ : ChartedSpace F' Γ) (_ : LieGroup 𝓘(ℝ, F') ∞ Γ),
      IsHarishChandraClass (G := Γ) 𝓘(ℝ, F') ∧
      letI : CompleteSpace F' := FiniteDimensional.complete ℝ F'
      haveI : LieGroup 𝓘(ℝ, F') (minSmoothness ℝ 3) Γ := LieGroup.of_le (n := ∞) (by simp)
      let U' := UniversalEnvelopingAlgebra ℂ (ComplexGroupLieAlgebra 𝓘(ℝ, F') Γ)
      ∀ z : U', (∀ u, Commute z u) → ∃ c : ℝ → ℂ,
      ∀ a : ℝ, ∀ B₀ ⊆ B,
      let π' := (kpLabelAction hν C.ε.val B₀ d a).comp Γ.subtype
      ∀ (hc : IsContinuousRepresentation π') [MeasurableSpace Γ] [BorelSpace Γ]
        (μArch : Measure Γ) [μArch.IsHaarMeasure],
      let L := integratedManifoldTestAction 𝓘(ℝ, F') π' hc μArch
      ∀ f, L (leftRegularTestEnvelopingAction 𝓘(ℝ, F') z f) = c a • L f) ∧
    let B' := {X ∈ B | HasKPCentralAction ν hν Ω X}
    let R := kpLabelAction hν C.ε.val B' d
    let ρ := fun a => (R a).comp C.traceFiniteMap
    let σ := fun a => (R a).comp Γ.subtype
    let U₀ := kpOutsideLevel C.datum.liftedLevel (Set.range (selected V))
    let ιv := fun v : V => C.traceFiniteInclusion v.val
    let τ := fun v : V => kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ
    let G₀ := fun v : V => (τ v).Extension
    ∀ D : ∀ v, LocalSplitData (projection (τ v)),
    (∀ v : V, @IsHomeomorph _ _ _ (D v).topology
      ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v.val 0 C.hc C.ρ C.hJ C.s C.hs).trans
        (kpFinitePlaceTwistedCoverEquiv hζ v.val 0 C.hc C.ρ).symm)) →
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
    ∀ (μv : ∀ v, Measure (G₀ v)) [∀ v, (μv v).IsHaarMeasure],
    ∀ (hn : ∀ a g x, ‖ρ a g x‖ = ‖x‖) (hc₀ : ∀ a v x, Continuous fun g => ρ a (ιv v g) x)
      (hσ : ∀ a, IsContinuousRepresentation (σ a)),
    ∀ [MeasurableSpace Γ] [BorelSpace Γ] (m : Measure Γ) [m.IsHaarMeasure],
    let Test := ManifoldTestFunction 𝓘(ℝ, E) Γ
    let Z := fun a (s : Test) (k : ∀ v, SchwartzBruhat (G₀ v)) =>
      let L := integratedManifoldTestAction 𝓘(ℝ, E) (σ a) (hσ a) m s
      let T := kpFiniteTests (ρ a) ιv μv (hn a) (hc₀ a) k (Finset.univ : Finset V).toList ∘L
        (L ∘L (fixedSpace (ρ a) U₀).starProjection)
      kpLabelExtension hν C.ε.val B' d a T
    let e := fun v : V => (kpFinitePlaceCoefficientCharacter hζ v.val C.ε.val C.ε.property).val
    let Tests := {k : ∀ v, SchwartzBruhat (G₀ v) // ∀ v a x,
      k v (inl (τ v) a * x) = (e v a : ℂ)⁻¹ * k v x}
    (∀ a s (k : Tests), IsTraceClass (Z a s k.val)) →
    let matchPair := fun (b : Test) (g : SmoothCompactKernel K 2) =>
      (∀ a x, b.val (jArch a * x) = (C.ε.val a : ℂ)⁻¹ * b.val x) ∧
      (∀ x ∈ tsupport b.val, ∀ v, IsRegularSemisimple (infiniteCoordinates K 2 (p x) v)) ∧
      g.val.val = kpArchRegularPullback C b.val
    let H := CanonicalL2 K 1
    let π₀ := canonicalAction K 1
    let Fv := fun p : Global.FinitePlace K => (HeightOneSpectrum.adicAbv K p).Completion
    let GL₀ := fun v : V => GeneralLinear 2 (Fv v.val)
    letI : ∀ p, MeasurableSpace (GeneralLinear 2 (Fv p)) := fun _ => borel _
    haveI : ∀ p, BorelSpace (GeneralLinear 2 (Fv p)) := fun _ => ⟨rfl⟩
    ∃ (i : ∀ p, FiniteCompletion K p ≃+* Fv p) (hi : ∀ p, Continuous (i p) ∧ Continuous (i p).symm),
    let m₀ := fun v : V => kpLinearCompletionHaar i hi 1 v.val
    haveI : ∀ v, (m₀ v).IsHaarMeasure := fun v =>
      (kpLinearCompletionChart v.val (i v.val) (hi v.val).1 (hi v.val).2 1).isHaarMeasure_map
        (GeneralLinearLocalChart.localHaar K 1 v.val)
    let Match := fun (k : Tests) (f : ∀ v, SchwartzBruhat (GL₀ v)) =>
      ∀ v, KPLinearOrbitalMatch (r := 1) (D v) (f v) (k.val v)
    ∀ r : V → ℝ≥0, (∀ v, 0 < r v ∧ (μv v).map (projection (τ v)) = r v • m₀ v) →
    ∃ (A : Set (Submodule ℂ H)) (d₀ : Submodule ℂ H → ℝ) (α : ℝ), 0 < α ∧
      let T := fun a (g : SmoothCompactKernel K 2) f => (kpOrbitalWordScale V n r 1 / (c : ℂ)) •
        (kpLinearRestrictedAction V ((α : ℂ) • g) (kpLinearCompletionTests i hi V f) ∘L
          (kpOrdinaryLabelSpace A d₀ a).starProjection)
      (∀ P ∈ A, IsIrreducibleSubrepresentation π₀ P) ∧ A.Pairwise (fun P Q => P ⟂ Q) ∧
      (sSup A).topologicalClosure = discretePart π₀ ∧
      (∀ a b g k f, matchPair b g → Match k f →
        let GLG := GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)
        ∃ (y : ℕ → ℝ) (I : ℕ → Set (KPAutomorphicQuotient C.datum C.rationalLift))
          (J : ℕ → Set (CanonicalQuotient K GLG)) (hI : ∀ i, MeasurableSet (I i))
          (hJ : ∀ i, MeasurableSet (J i)) (M N : ℕ → Words → ℂ),
          Tendsto y atTop atTop ∧ Tendsto (fun i => ν (I i)ᶜ) atTop (𝓝 0) ∧
          Tendsto (fun i => canonicalMeasure K GLG (J i)ᶜ) atTop (𝓝 0) ∧
          KPLineExpansion y M ∧ KPLineExpansion y N ∧
          ∀ l : Words, ∃ c : ℂ, Tendsto (fun i =>
            (t (Z a b k.val) l (hI i) + M i l) -
            (ordinaryCutoffTrace (K := K) (ordinaryWordOperator (K := K) V l * (T a g f))
              (hJ i) + N i l) - (y i : ℂ) * c) atTop (𝓝 0)) ∧
      ∀ P ∈ A, OutsideSpherical (K := K) V P →
        (∃ a b g k f, matchPair b g ∧ Match k f ∧ 0 < (kpDiscreteTraceWeight A (T a g f) P).re) →
      let R := canonicalL2BoundedRightAction (isConnectedReductive_generalLinear K (Fin (1 + 1)))
      ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
        (σ : InfiniteAdelicGL K 2 →* (X →L[ℂ] X)) (hσ : IsIrreducibleUnitaryRepresentation σ),
        (∃ J : X →ₗᵢ[ℂ] CanonicalL2 K 1, (∀ x, J x ∈ P) ∧ ∀ b x, J (σ b x) =
          R (ofInfinite K _ ((GeneralLinearGroupPoints.infiniteHomeomorph K 2).symm b)) (J x)) →
      let t₀ := fun g : SmoothCompactKernel K 2 =>
        operatorTrace (integratedKernel (leftHaarMeasure K 2) σ hσ.1 ((α : ℂ) • g))
      (∃ b g, matchPair b g ∧ t₀ g ≠ 0) →
      ∃ π' : IrreducibleUnitaryHilbertRepresentation.{0,0} Γ UArch,
        ∀ b g, matchPair b g → ‖t₀ g‖ = ‖operatorTrace (π'.integratedAction 𝓘(ℝ, E) m b)‖

end Langlands.KazhdanPatterson
