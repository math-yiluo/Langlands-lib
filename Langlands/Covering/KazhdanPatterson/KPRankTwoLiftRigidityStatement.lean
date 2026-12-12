import Langlands.Covering.KazhdanPatterson.KPGlobalLiftStatement

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

/-- Rigidity for genuine discrete subspaces in rank two under agreement of their linear
lifts at almost all finite places. The two linear lifts need only be equivalent, and no global
realization of them is assumed. -/
def KPRankTwoLiftRigidityStatement : Prop :=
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
  ∀ (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε),
  ∀ (ν : Measure (KPAutomorphicQuotient
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs)
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 hc ρ hJ s hs hcoeff hTor)))
    (hν : IsKPQuotientRightInvariant _ _ ν), ν ≠ 0 → IsFiniteMeasure ν →
  ∀ V V' : Submodule ℂ (Lp ℂ 2 ν), IsKPDiscreteAutomorphicRepresentation ν hν ε V →
    IsKPDiscreteAutomorphicRepresentation ν hν ε V' →
    (∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      ∃ (Wt W Wt' W' : Type) (_ : AddCommGroup Wt) (_ : Module ℂ Wt)
        (_ : AddCommGroup W) (_ : Module ℂ W) (_ : AddCommGroup Wt') (_ : Module ℂ Wt')
        (_ : AddCommGroup W') (_ : Module ℂ W')
        (τt : Representation ℂ (kpFinitePlaceTwistedCocycle hζ v 0 hc ρ).Extension Wt)
        (τ : Representation ℂ (GeneralLinear 2 (HeightOneSpectrum.adicAbv K v).Completion) W)
        (τt' : Representation ℂ (kpFinitePlaceTwistedCocycle hζ v 0 hc ρ).Extension Wt')
        (τ' : Representation ℂ (GeneralLinear 2 (HeightOneSpectrum.adicAbv K v).Completion) W'),
        IsKPL2RightTranslationIsotypic ν hν τt
          (kpFinitePlaceTwistedAdelicEmbedding hζ v 0 hc ρ hJ s hs) V ∧
        IsKPL2RightTranslationIsotypic ν hν τt'
          (kpFinitePlaceTwistedAdelicEmbedding hζ v 0 hc ρ hJ s hs) V' ∧
        IsKPFinitePlaceLocalLift hζ v 0 hc ρ hJ s hs ε hε τt τ ∧
        IsKPFinitePlaceLocalLift hζ v 0 hc ρ hJ s hs ε hε τt' τ' ∧
        Nonempty (τ.Equiv τ')) → V' = V

end Langlands.KazhdanPatterson
