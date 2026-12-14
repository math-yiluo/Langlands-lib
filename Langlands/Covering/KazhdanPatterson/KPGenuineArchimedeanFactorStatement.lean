import Langlands.Covering.KazhdanPatterson.KPGlobalLiftStatement
import Langlands.Covering.KazhdanPatterson.KPDiscreteArchimedeanFactorStatement

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global NumberField
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open Langlands.Analysis Langlands.TraceFormula.IsotypicTrace
open scoped _root_.InnerProductSpace Classical

set_option maxHeartbeats 1500000 in
/-- An irreducible archimedean action with a uniform finite level inside a
genuine discrete automorphic representation. -/
def KPGenuineArchimedeanFactorStatement : Prop :=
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
  ∀ (X : Submodule ℂ (Lp ℂ 2 ν)) (hX : IsKPDiscreteAutomorphicRepresentation ν hν ε X),
    let R := restrictAction (kpL2RightOperator ν hν) X hX.2.2.2.1
    let B := A.coverMap.comp (A.restrictIn (kpArchimedeanPlaces K)ᶜ)
    ∃ W : Submodule ℂ X, IsIrreducibleInvariantSubspace
        (R.comp (kpPureArchimedeanSubgroup A).subtype) W ∧
      (∀ b, ∃ c : ℂ, ∀ x ∈ W, ∀ y ∈ W, ⟪y, R (B b) x⟫_ℂ = c * ⟪y, x⟫_ℂ) ∧
      ∃ S : Finset (KTheory.NumberFieldPlace K), ∀ b ∈ A.levelFamiliesAway S,
        ∀ x ∈ W, R (A.coverMap b) x = x

end Langlands.KazhdanPatterson
