import Langlands.Covering.KazhdanPatterson.KPGlobalLiftStatement

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global NumberField
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

set_option maxHeartbeats 1200000 in
/-- Almost everywhere, all compatible smooth isotypic components of a nonzero
subspace have a nonzero vector fixed by the transported lifted level. -/
def KPDiscreteSphericalComponentStatement : Prop :=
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
  ∀ X : Submodule ℂ (Lp ℂ 2 ν), X ≠ ⊥ →
  ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
    Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n ∧
    let e := (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs).trans
      (kpFinitePlaceTwistedCoverEquiv hζ v c hc ρ).symm
    let L := (A.liftedLevel (.inl v)).map e.toMonoidHom
    ∀ D : LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v c hc ρ)),
      @IsHomeomorph _ _ _ D.topology e →
    letI := D.topology
    IsOpen (L : Set (kpFinitePlaceTwistedCocycle hζ v c hc ρ).Extension) ∧
    IsCompact (L : Set (kpFinitePlaceTwistedCocycle hζ v c hc ρ).Extension) ∧
    ∀ (U : Type) [AddCommGroup U] [Module ℂ U]
      (π : Representation ℂ (kpFinitePlaceTwistedCocycle hζ v c hc ρ).Extension U),
      IsSmooth π → IsKPL2RightTranslationIsotypic ν hν π
        (kpFinitePlaceTwistedAdelicEmbedding hζ v c hc ρ hJ s hs) X →
      fixedVectors π L ≠ ⊥

end Langlands.KazhdanPatterson
