import Langlands.Representation.RealReductive.CompactCartanCentralCharacter
import Langlands.Representation.RealReductive.CompactCartanLowestWeightHilbert
import Langlands.Representation.RealReductive.CompactCartanRhoDominance
import Langlands.Representation.RealReductive.ConnectedLimitPrimaryReduction
import Langlands.Representation.RealReductive.ConnectedNondegenerateLimitTemperedRealizationStatement
import Langlands.Representation.RealReductive.EllipticCartanLocalRepresentations
import Langlands.Representation.RealReductive.SingularTranslationAdmissibleLimit

/-! # Unitary realization of the translated limit at a prescribed parameter -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Langlands.Archimedean
open scoped Langlands.RealReductive

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- The limit condition depends only on the Harish-Chandra module. The
translated image retains the same regular parameter and finite factor. -/
theorem isLimitOfDiscreteSeries_of_hilbertGKModule_equivalent
    {t : LieSubalgebra ℝ R.lieAlgebra} {lam : t →ₗ[ℝ] ℂ} {Δ : Set (t →ₗ[ℝ] ℂ)}
    {π σ : HilbertRepresentation.{v,w} G} (h : R.IsLimitOfDiscreteSeries t lam Δ π)
    (he : (hilbertGKModule R π).IsEquivalent (hilbertGKModule R σ)) :
    R.IsLimitOfDiscreteSeries t lam Δ σ := by
  obtain ⟨ht, hLam, hΔ, hDom, m, hm, hmDom, hmReg, mS, mB, μ, τ, hτ,
    F, hFDim, hFIrr, χ, hχ, ρ, d, ρτ, dτ, ρF, dF, hπ, hτHC, hFHC, hLowest, hImage⟩ := h
  have hcan := isHarishChandraModuleOf_harishChandra R π.toFrechet
  rw [hπ.compactAction_eq hcan, hπ.lieAction_eq hcan] at hImage
  obtain ⟨T, hi, hK, hL, hr⟩ := hImage
  obtain ⟨e, he⟩ := he.symm
  refine ⟨ht, hLam, hΔ, hDom, m, hm, hmDom, hmReg, mS, mB, μ, τ, hτ,
    F, hFDim, hFIrr, χ, hχ, _, _, ρτ, dτ, ρF, dF,
    isHarishChandraModuleOf_harishChandra R σ.toFrechet, hτHC, hFHC, hLowest,
    T.comp e.toLinearMap, hi.comp e.injective, ?_, ?_, ?_⟩
  · exact fun k x => (congrArg T (he.1 k x)).trans (hK k (e x))
  · exact fun Z x => (congrArg T (he.2 Z x)).trans (hL Z (e x))
  · rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr e.surjective, Submodule.map_top, hr]

/-- Unitary realizations for admissible Hilbert limits at singular nondegenerate
parameters on this group. Only the Harish-Chandra modules need agree. -/
def HasUnitaryLimitRealizations : Prop :=
  ∀ (t : LieSubalgebra ℝ R.lieAlgebra) (lam : t →ₗ[ℝ] ℂ) (Δ : Set (t →ₗ[ℝ] ℂ))
    (π : HilbertRepresentation.{v,w} G), IsAdmissibleLC π.action R.maximalCompact →
    R.IsLimitOfDiscreteSeries t lam Δ π → ¬ R.IsRegularParameter t lam →
    R.IsNondegenerateParameter t lam Δ →
    ∃ σ : HilbertRepresentation.{v,w} G, σ.IsIrreducible ∧ σ.IsUnitary ∧
      (hilbertGKModule R π).IsEquivalent (hilbertGKModule R σ)

theorem hasUnitaryLimitRealizations_of_temperedRealization [ConnectedSpace G]
    (h : ConnectedNondegenerateLimitTemperedRealizationStatement.{u,v,w}) :
    R.HasUnitaryLimitRealizations.{u,v,w} := by
  intro t lam Δ π _ hπ _ hnd
  let := R.locallyCompactSpace_zeroGroup
  let : MeasurableSpace R.zeroGroup := borel R.zeroGroup
  let : BorelSpace R.zeroGroup := ⟨rfl⟩
  obtain ⟨σ,hirr,hunit,_,he⟩ := h A G R Measure.haar t lam Δ π hπ hnd
  exact ⟨σ,hirr,hunit,he⟩

/-- Regular-parameter existence on the full slice and unitary realizations of
admissible singular limits imply existence at every prescribed nondegenerate wall. -/
theorem nondegenerateLimitExistence_of_unitaryRealizations
    (hreg : DiscreteSeriesRegularParameterExistenceOnFullSliceStatement.{u,v,w} R)
    (hreal : ConnectedSpace G → R.HasUnitaryLimitRealizations.{u,v,w}) :
    NondegenerateLimitExistenceStatement.{u,v,w} R := by
  intro hconn t lam Δ ht hΔ hdom hint hsing hnd
  let := R.locallyCompactSpace_zeroGroup
  obtain ⟨hp,hr,_⟩ := R.regularHarishChandraParameter_add_two_rho ht hΔ hdom hint
  obtain ⟨π,hπ⟩ := hreg hconn (R.zeroGroup_eq_top_of_isCompactCartan ht) Measure.haar
    inferInstance t _ ht hp hr
  obtain ⟨F,hFfin,hFirr,ρF,dF,hF,hlow⟩ :=
    R.exists_hilbertLowestWeightRepresentation.{u,v,w} ht hΔ
  obtain ⟨δ,hadm,hδ⟩ := R.exists_admissibleLimitOfDiscreteSeries_of_two_rho ht hΔ hdom hint
    hπ hFfin hFirr hF hlow (R.isInfinitesimalCharacterOfParameter_compactCartanCentralCharacter ht hΔ lam)
  obtain ⟨σ,hirr,hunit,he⟩ := hreal hconn t lam Δ δ hadm hδ hsing hnd
  exact ⟨σ, hirr, hunit, R.isLimitOfDiscreteSeries_of_hilbertGKModule_equivalent hδ he⟩

/-- It suffices to obtain both inputs under the split-rank bound. -/
theorem nondegenerateLimitExistenceRankOne_of_unitaryRealizations
    (hreg : R.HasSplitRankAtMostOne →
      DiscreteSeriesRegularParameterExistenceOnFullSliceStatement.{u,v,w} R)
    (hreal : R.HasSplitRankAtMostOne → ConnectedSpace G → R.HasUnitaryLimitRealizations.{u,v,w}) :
    NondegenerateLimitExistenceRankOneStatement.{u,v,w} R :=
  fun hr => R.nondegenerateLimitExistence_of_unitaryRealizations (hreg hr) (hreal hr)

end Langlands.RealReductive.RealReductiveGroup
