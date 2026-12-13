import Langlands.Covering.KazhdanPatterson.KPGlobalLiftStatement

import Langlands.Representation.Character.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open Langlands.HarmonicAnalysis MeasureTheory.Measure

/-- The sum of product traces is identically zero or is one irreducible product trace. -/
def HasSimpleProductTrace (P : Type) [Fintype P] (G : P → Type) [∀ v, Group (G v)]
    [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
    [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, TotallyDisconnectedSpace (G v)]
    [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    (μ : ∀ v, Measure (G v)) [∀ v, IsHaarMeasure (μ v)]
    (ι : Type) (U : ι → P → Type) [∀ i v, AddCommGroup (U i v)]
    [∀ i v, Module ℂ (U i v)] (π : ∀ i v, Representation ℂ (G v) (U i v))
    (hπ : ∀ i v, IsAdmissible (π i v)) : Prop :=
  let tr := fun (f : ∀ v, SchwartzBruhat (G v)) i =>
    ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (f v)
  (∀ f, HasSum (tr f) 0) ∨
    ∃ (W : P → Type) (_ : ∀ v, AddCommGroup (W v)) (_ : ∀ v, Module ℂ (W v))
      (τ : ∀ v, Representation ℂ (G v) (W v)) (ht : ∀ v, IsAdmissible (τ v)),
      (∀ v, (τ v).IsIrreducible) ∧
      ∀ f, HasSum (tr f) (∏ v, Character.distribution (μ v) (τ v) (ht v) (f v))

set_option maxHeartbeats 1600000 in
/-- The fixed-central-character trace comparison starting with a genuine discrete
summand, with prescribed components outside a sufficiently large finite set. -/
def KPRankTwoDiscreteTraceComparisonStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection 2 (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup 2 (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection 2 (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin 3) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot 3)
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection 2 K))
    [∀ v, TopologicalSpace
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).localCocycle
        v).Extension]
    [∀ v, IsTopologicalGroup
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).localCocycle
        v).Extension],
    (∀ᶠ v in cofinite,
      IsOpen ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).liftedLevel v :
        Set ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).localCocycle
          v).Extension)) →
    (∀ v, IsLocalHomeomorph
      (projection ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).localCocycle
        v))) →
  ∀ (ε : rootsOfUnity n K →* ℂˣ) (_hε : Function.Injective ε),
  ∀ (ν : Measure (KPAutomorphicQuotient
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs)
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 hc ρ hJ s hs hcoeff hTor)))
    (hν : IsKPQuotientRightInvariant _ _ ν), ν ≠ 0 → IsFiniteMeasure ν →
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 hc ρ hJ s hs hcoeff hTor
  ∀ (χ : Subgroup.center D.cocycle.Extension →* ℂˣ), (letI := D.adelicTopology; Continuous χ) →
    (∀ z : Subgroup.center D.cocycle.Extension, z.val ∈ kpAutomorphicSubgroup D σ → χ z = 1) →
  let central := fun X : Submodule ℂ (Lp ℂ 2 ν) =>
    ∀ z : Subgroup.center D.cocycle.Extension, ∀ w ∈ X, kpL2RightAction ν hν z.val w = (χ z : ℂ) • w
  ∀ V : Submodule ℂ (Lp ℂ 2 ν), IsKPDiscreteAutomorphicRepresentation ν hν ε V → central V →
  let common := fun (v : HeightOneSpectrum (𝓞 K)) (X : Submodule ℂ (Lp ℂ 2 ν)) =>
      ∃ (Wt : Type) (_ : AddCommGroup Wt) (_ : Module ℂ Wt)
        (τt : Representation ℂ (kpFinitePlaceTwistedCocycle hζ v 0 hc ρ).Extension Wt)
        (Dv : LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v 0 hc ρ))),
        @IsHomeomorph _ _ _ Dv.topology
          ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v 0 hc ρ hJ s hs).trans
            (kpFinitePlaceTwistedCoverEquiv hζ v 0 hc ρ).symm) ∧
        τt.IsIrreducible ∧ (letI := Dv.topology; IsAdmissible τt) ∧
        IsKPL2RightTranslationIsotypic ν hν τt
          (kpFinitePlaceTwistedAdelicEmbedding hζ v 0 hc ρ hJ s hs) V ∧
        IsKPL2RightTranslationIsotypic ν hν τt
          (kpFinitePlaceTwistedAdelicEmbedding hζ v 0 hc ρ hJ s hs) X
  ∀ T : Finset (HeightOneSpectrum (𝓞 K)), (∀ v ∉ T, common v V) →
  ∃ S : Finset (HeightOneSpectrum (𝓞 K)), T ⊆ S ∧
  let packet := {X | IsKPDiscreteAutomorphicRepresentation ν hν ε X ∧ central X ∧
    ∀ v ∉ S, common v X}
  ∀ A : Set (Submodule ℂ (Lp ℂ 2 ν)), V ∈ A → A ⊆ packet → A.Pairwise (fun X Y => X ⟂ Y) →
    (∀ X ∈ packet, X ≤ (sSup A).topologicalClosure) →
  let G := fun v : S => (kpFinitePlaceTwistedCocycle hζ v.1 0 hc ρ).Extension
  ∃ B : ∀ v : S, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.1 0 hc ρ)),
    (∀ v : S, @IsHomeomorph _ _ _ (B v).topology
      ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v.1 0 hc ρ hJ s hs).trans
        (kpFinitePlaceTwistedCoverEquiv hζ v.1 0 hc ρ).symm)) ∧
  letI : ∀ v, TopologicalSpace (G v) := fun v => (B v).topology
  haveI : ∀ v, IsTopologicalGroup (G v) := fun v => (B v).isTopologicalGroup
  haveI : ∀ v, T2Space (G v) := fun v => (B v).t2Space
  haveI : ∀ v, LocallyCompactSpace (G v) := fun v => (B v).locallyCompactSpace
  haveI : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    let F := (HeightOneSpectrum.adicAbv K v.1).Completion
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 2
    exact (B v).totallyDisconnectedSpace
  letI : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  haveI : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  ∃ (μ : ∀ v, Measure (G v)) (_ : ∀ v, IsHaarMeasure (μ v))
    (U : A → S → Type) (_ : ∀ i v, AddCommGroup (U i v)) (_ : ∀ i v, Module ℂ (U i v))
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v)),
    (∀ i v, IsKPL2RightTranslationIsotypic ν hν (π i v)
      (kpFinitePlaceTwistedAdelicEmbedding hζ v.1 0 hc ρ hJ s hs) i.val ∧
        (π i v).IsIrreducible) ∧
    HasSimpleProductTrace S G μ A U π hπ

end Langlands.KazhdanPatterson
