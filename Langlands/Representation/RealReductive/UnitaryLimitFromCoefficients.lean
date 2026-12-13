import Langlands.Representation.RealReductive.TemperedCoefficientUnitarity
import Langlands.Representation.RealReductive.NondegenerateLimitRealization
import Langlands.Representation.RealReductive.UnitaryTensoringImage

/-! # Unitary realization of irreducible limits from their coefficients -/

noncomputable section

open MeasureTheory Langlands.Archimedean
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- A unitary realization on a possibly different Hilbert space, with the original
Harish-Chandra module up to equivalence. -/
theorem exists_unitary_of_temperedBifinite (π : HilbertRepresentation.{v,w} G)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] (μ : Measure R.zeroGroup)
    [μ.IsHaarMeasure] (hI : R.IsInnerType) (h₀ : R.zeroGroup = ⊤)
    (hadm : IsAdmissibleLC π.action R.maximalCompact) (hirr : (hilbertGKModule R π).IsIrreducible)
    (htemp : HasTemperedBifiniteCoefficients R π μ) :
    ∃ σ : HilbertRepresentation.{v,w} G, σ.IsIrreducible ∧ σ.IsUnitary ∧
      (hilbertGKModule R π).IsEquivalent (hilbertGKModule R σ) := by
  obtain ⟨b,hb⟩ := R.isUnitarizable_of_temperedBifinite π μ hI h₀ hadm hirr htemp
  have hHC := isHarishChandraModuleOf_harishChandra R π.toFrechet
  have hA := isAdmissibleGKModule_of_isHarishChandraModuleOf (H := π) hadm hHC
  obtain ⟨H,e,h⟩ := UnitaryCompletion.exists_isUnitaryGlobalization b hHC.2.2 hA
    (fun Y => hb ((1 : ℂ) ⊗ₜ[ℝ] Y) ⟨Y,rfl⟩)
  exact ⟨H, h.isIrreducible hirr, h.1, e, h.map_k, h.map_lie⟩

/-- For a fixed group, the two properties of admissible singular limits used
in the coefficient argument. Only one Haar measure per representation is required. -/
def HasIrreducibleLimitsWithTemperedCoefficients : Prop :=
  ∀ (t : LieSubalgebra ℝ R.lieAlgebra) (lam : t →ₗ[ℝ] ℂ) (Δ : Set (t →ₗ[ℝ] ℂ))
    (π : HilbertRepresentation.{v,w} G), IsAdmissibleLC π.action R.maximalCompact →
    R.IsLimitOfDiscreteSeries t lam Δ π → ¬ R.IsRegularParameter t lam →
    R.IsNondegenerateParameter t lam Δ → (hilbertGKModule R π).IsIrreducible ∧
      ∃ (_ : MeasurableSpace R.zeroGroup) (_ : BorelSpace R.zeroGroup) (μ : Measure R.zeroGroup),
        μ.IsHaarMeasure ∧ HasTemperedBifiniteCoefficients R π μ

theorem hasIrreducibleLimitsWithTemperedCoefficients_of_connected [ConnectedSpace G]
    (hs : ConnectedNondegenerateLimitIrreducibleStatement.{u,v,w})
    (hc : ConnectedIrreducibleLimitCoefficientsStatement.{u,v,w}) :
    R.HasIrreducibleLimitsWithTemperedCoefficients.{u,v,w} := by
  intro t lam Δ π ha hl _ hn
  have hirr := hs A G R t lam Δ π hl hn
  have hπ : π.IsIrreducible :=
    (isTopologicallyIrreducibleLC_iff_isIrreducibleGKModule (π := π.toFrechet) ha
      (isHarishChandraModuleOf_harishChandra R π.toFrechet)).mpr hirr
  let := R.locallyCompactSpace_zeroGroup
  let : MeasurableSpace R.zeroGroup := borel R.zeroGroup
  let : BorelSpace R.zeroGroup := ⟨rfl⟩
  exact ⟨hirr, inferInstance, inferInstance, Measure.haar, inferInstance,
    hc A G R Measure.haar t lam Δ π hl hπ⟩

theorem hasUnitaryLimitRealizations_of_coefficients [ConnectedSpace G]
    (h : R.HasIrreducibleLimitsWithTemperedCoefficients.{u,v,w}) :
    R.HasUnitaryLimitRealizations.{u,v,w} := by
  intro t lam Δ π ha hl hs hn
  obtain ⟨hirr,m,b,μ,hμ,hc⟩ := h t lam Δ π ha hl hs hn
  exact R.exists_unitary_of_temperedBifinite π μ R.isInnerType_of_connectedSpace
    (R.zeroGroup_eq_top_of_isCompactCartan hl.1) ha hirr hc

theorem nondegenerateLimitExistenceRankOne_of_coefficients
    (hreg : R.HasSplitRankAtMostOne →
      DiscreteSeriesRegularParameterExistenceOnFullSliceStatement.{u,v,w} R)
    (hlim : R.HasSplitRankAtMostOne → ConnectedSpace G →
      R.HasIrreducibleLimitsWithTemperedCoefficients.{u,v,w}) :
    NondegenerateLimitExistenceRankOneStatement.{u,v,w} R :=
  R.nondegenerateLimitExistenceRankOne_of_unitaryRealizations hreg fun hr hconn =>
    R.hasUnitaryLimitRealizations_of_coefficients (hlim hr hconn)

end Langlands.RealReductive.RealReductiveGroup
