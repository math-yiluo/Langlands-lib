import Langlands.Covering.KazhdanPatterson.KPGlobalLiftStatement

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global NumberField
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open scoped Classical

set_option maxHeartbeats 1500000 in
/-- Outside a finite set depending on a single genuine representation, each
shared local model gives an isotypic model with a fixed line on the original cover. -/
def KPCommonSphericalModelsStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r' : ℕ) (c : ℤ)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (r' + 1) (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup (r' + 1) (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (r' + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin (r' + 1 + 1)) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear (r' + 1 + 1) (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r' + 1 + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection (r' + 1) K))
    [∀ v, TopologicalSpace
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    [∀ v, IsTopologicalGroup
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension],
  let A := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  (∀ᶠ v in cofinite, IsOpen (A.liftedLevel v : Set (A.localCocycle v).Extension)) →
  (∀ v, IsLocalHomeomorph (projection (A.localCocycle v))) →
  ∀ (ν : Measure (KPAutomorphicQuotient A
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)))
    (hν : IsKPQuotientRightInvariant A _ ν), IsFiniteMeasure ν →
  ∀ (ε : rootsOfUnity n K →* ℂˣ), Function.Injective ε →
  ∀ V : Submodule ℂ (Lp ℂ 2 ν), IsKPDiscreteAutomorphicRepresentation ν hν ε V →
  let common := fun (v : HeightOneSpectrum (𝓞 K)) (X : Submodule ℂ (Lp ℂ 2 ν)) =>
      ∃ (Wt : Type) (_ : AddCommGroup Wt) (_ : Module ℂ Wt)
        (τt : Representation ℂ (kpFinitePlaceTwistedCocycle hζ v c hc ρ).Extension Wt)
        (Dv : LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v c hc ρ))),
        @IsHomeomorph _ _ _ Dv.topology
          ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs).trans
            (kpFinitePlaceTwistedCoverEquiv hζ v c hc ρ).symm) ∧
        τt.IsIrreducible ∧ (letI := Dv.topology; IsAdmissible τt) ∧
        IsKPL2RightTranslationIsotypic ν hν τt
          (kpFinitePlaceTwistedAdelicEmbedding hζ v c hc ρ hJ s hs) V ∧
        IsKPL2RightTranslationIsotypic ν hν τt
          (kpFinitePlaceTwistedAdelicEmbedding hζ v c hc ρ hJ s hs) X
  ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
    ∀ X : Submodule ℂ (Lp ℂ 2 ν), common v X →
    let i : KTheory.NumberFieldPlace K := Sum.inl v
    IsOpen (A.liftedLevel i : Set (A.localCocycle i).Extension) ∧
    IsCompact (A.liftedLevel i : Set (A.localCocycle i).Extension) ∧
    ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U)
      (τ : Representation ℂ (A.localCocycle i).Extension U),
      IsAdmissible τ ∧ τ.IsIrreducible ∧ IsKPL2RightTranslationIsotypic ν hν τ (A.localEmbedding i) X ∧
      fixedVectors τ (A.liftedLevel i) ≠ ⊥ ∧ Module.finrank ℂ (fixedVectors τ (A.liftedLevel i)) ≤ 1

end Langlands.KazhdanPatterson
