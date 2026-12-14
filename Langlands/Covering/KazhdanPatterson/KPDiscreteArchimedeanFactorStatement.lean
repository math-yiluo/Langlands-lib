import Langlands.Covering.KazhdanPatterson.KPDiscreteCentralCharacter
import Langlands.Covering.KazhdanPatterson.KPFiniteSliceExpansion
import Langlands.Covering.KazhdanPatterson.KPIntertwiningPlaceSplit
import Langlands.Representation.Unitary.FixedVectorOperatorAlgebra
import Langlands.Representation.Unitary.UnitaryIsotypicHilbertSumStatement

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Analysis _root_.Topology
open Langlands.TraceFormula.IsotypicTrace
open NormalizedTwoCocycle.Extension (projection)
open scoped InnerProductSpace Classical

attribute [local instance] trivialCoefficientAction

/-- The right regular action with bounded operators as its values. -/
def kpL2RightOperator {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
    {A : Type} [CommGroup A]
    {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A}
    {σ : RationalGL K r →* D.cocycle.Extension}
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    (ν : Measure (KPAutomorphicQuotient D σ)) (hν : IsKPQuotientRightInvariant D σ ν) :
    D.cocycle.Extension →* (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) where
  toFun g := (kpL2RightTranslate ν hν g).toContinuousLinearMap
  map_one' := by
    ext1 x
    exact LinearMap.congr_fun (map_one (kpL2RightAction ν hν)) x
  map_mul' g h := by
    ext1 x
    exact LinearMap.congr_fun (map_mul (kpL2RightAction ν hν) g h) x

set_option maxHeartbeats 800000 in
/-- An irreducible discrete summand with admissible local models spherical on
at most a line almost everywhere contains an irreducible archimedean factor
with scalar compression of finite translations. -/
def KPDiscreteArchimedeanFactorStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n r : ℕ) [NeZero n] (A : Type) [CommGroup A]
    [Finite A] (D : RestrictedProductCocycleData (adelicTameLinearLevel
      (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) r) A)
    (σ : RationalGL K r →* D.cocycle.Extension)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension],
    r ≠ 0 → (∀ a : A, a ^ n = 1) →
    (∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ) →
    (∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)) →
    (∀ v, IsLocalHomeomorph (projection (D.localCocycle v))) →
    ∀ (ν : Measure (KPAutomorphicQuotient D σ)) (hν : IsKPQuotientRightInvariant D σ ν)
      [IsFiniteMeasure ν] (X : Submodule ℂ (Lp ℂ 2 ν))
      (hX : IsIrreducibleSubrepresentation (kpL2RightAction ν hν) X),
    (∀ v ∉ kpArchimedeanPlaces K, ∀ U ∈ 𝓝 (1 : (D.localCocycle v).Extension),
      ∃ L : OpenSubgroup (D.localCocycle v).Extension, IsCompact (L : Set (D.localCocycle v).Extension) ∧ (L : Set (D.localCocycle v).Extension) ⊆ U) →
    (∃ S : Finset (KTheory.NumberFieldPlace K), ∀ v ∉ kpArchimedeanPlaces K,
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (τ : Representation ℂ (D.localCocycle v).Extension V),
        IsAdmissible τ ∧ IsKPL2RightTranslationIsotypic ν hν τ (D.localEmbedding v) X ∧
        (v ∉ S → IsCompact (D.liftedLevel v : Set (D.localCocycle v).Extension) ∧
          Module.finrank ℂ (fixedVectors τ (D.liftedLevel v)) ≤ 1)) →
    let R := restrictAction (kpL2RightOperator ν hν) X hX.2.2.1
    let B := D.coverMap.comp (D.restrictIn (kpArchimedeanPlaces K)ᶜ)
    ∃ W : Submodule ℂ X, IsIrreducibleInvariantSubspace
        (R.comp (kpPureArchimedeanSubgroup D).subtype) W ∧
      (∀ b, ∃ c : ℂ, ∀ x ∈ W, ∀ y ∈ W, ⟪y, R (B b) x⟫_ℂ = c * ⟪y, x⟫_ℂ) ∧
      ∃ S : Finset (KTheory.NumberFieldPlace K), ∀ b ∈ D.levelFamiliesAway S,
        ∀ x ∈ W, R (D.coverMap b) x = x

end Langlands.KazhdanPatterson
