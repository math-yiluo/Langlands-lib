import Langlands.Covering.KazhdanPatterson.KPSectionAverageFixedEuler
import Langlands.Covering.KazhdanPatterson.KPSimpleSelectedIntegral
import Langlands.Global.Factors.HeckeThetaCoefficients

/-! # A common set of places for two star averages -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter NumberField KTheory
open Langlands.Global Langlands.Global.CompletionPadic Langlands.Global.HeckeTheta
open Langlands.HarmonicAnalysis
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ q, TopologicalSpace (D.localCocycle q).Extension]

local notation "V" => KTheory.NumberFieldPlace K
local notation "F" => Langlands.Global.FinitePlace K

private theorem subset_kpSelectedCoverPlaces (T : Finset V) (S : Finset F)
    (h : finitePlacesOf T ⊆ S) : T ⊆ kpSelectedCoverPlaces S := by
  intro q hq
  rcases q with v | w
  · exact Finset.inl_mem_disjSum.mpr (h (mem_finitePlacesOf.mpr hq))
  · exact Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)

/-- One finite set of places can contain a prescribed set, the conductor
supports and the omitted-place exceptions for both star averages and both
restricted representatives. -/
def KPSectionAverageCommonPlacesStatement : Prop :=
  have := ‹NeZero n›;
  (∀ᶠ q in cofinite, IsOpen (D.liftedLevel q : Set (D.localCocycle q).Extension)) →
  ∀ (H H' : ∀ q, Subgroup (D.localCocycle q).Extension),
    IsKPLocalMaximalAbelianFamily D H → IsKPLocalMaximalAbelianFamily D H' →
    ∀ (ξ : kpAdelicLocalProduct D H →* ℂˣ) (ξ' : kpAdelicLocalProduct D H' →* ℂˣ),
      (letI := D.adelicTopology; Continuous ξ) → (letI := D.adelicTopology; Continuous ξ') →
    ∀ (χ : HeckeCharacter K)
      (ψf : ∀ v : F, @UnitaryAdditiveCharacter (padicField v).Carrier _ (topologicalData v).topology),
      (∃ S : Finset F, ∀ v ∉ S, (topologicalData v).additiveConductor (ψf v) = 0) →
    ∀ (T : Finset V) (a x : D.RestrictedLocalCovers),
      ∃ S : Finset F,
        T ⊆ kpSelectedCoverPlaces S ∧
        (∀ v ∉ S, (topologicalData v).additiveConductor (ψf v) = 0 ∧
          (topologicalData v).multiplicativeConductor (χ.finiteComponent v) = 0) ∧
        ∀ q ∉ kpSelectedCoverPlaces S,
          KPSectionAverageTailConditions D H ξ q ∧ KPSectionAverageTailConditions D H' ξ' q ∧
            a q ∈ D.liftedLevel q ∧ x q ∈ D.liftedLevel q

theorem kpSectionAverageCommonPlaces : KPSectionAverageCommonPlacesStatement D := by
  intro hOpen H H' hH hH' ξ ξ' hξ hξ' χ ψf hψ T a x
  obtain ⟨Sψ, hSψ⟩ := hψ
  obtain ⟨Sχ, hSχ⟩ := exists_finset_conductor_eq_zero χ
  have htail : ∀ᶠ q in cofinite, KPSectionAverageTailConditions D H ξ q ∧
      KPSectionAverageTailConditions D H' ξ' q ∧ a q ∈ D.liftedLevel q ∧ x q ∈ D.liftedLevel q :=
    (eventually_kpSectionAverageTailConditions D hOpen hH ξ hξ).and
      ((eventually_kpSectionAverageTailConditions D hOpen hH' ξ' hξ').and (a.eventually.and x.eventually))
  let U := (eventually_cofinite.mp htail).toFinset
  let S := (Sψ ∪ Sχ) ∪ finitePlacesOf (T ∪ U)
  have hsub : T ∪ U ⊆ kpSelectedCoverPlaces S :=
    subset_kpSelectedCoverPlaces (T ∪ U) S Finset.subset_union_right
  refine ⟨S, Finset.subset_union_left.trans hsub, fun v hv => ⟨?_, ?_⟩, ?_⟩
  · exact hSψ v (fun h => hv (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  · exact hSχ v (fun h => hv (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  · intro q hq
    by_contra hn
    have hqU : q ∈ U := (eventually_cofinite.mp htail).mem_toFinset.mpr hn
    exact hq (hsub (Finset.mem_union_right _ hqU))

end Langlands.KazhdanPatterson
