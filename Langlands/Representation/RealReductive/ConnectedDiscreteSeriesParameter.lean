import Langlands.Representation.RealReductive.CayleyLeviRepresentation
import Langlands.Representation.RealReductive.DiscreteSeriesParametrizationProof
import Langlands.Representation.RealReductive.ReductiveRealizationDiscreteSeriesParameter
import Langlands.Representation.RealReductive.CartanIdentityComponentRoots
import Langlands.Representation.Archimedean.FiniteIndexSquareIntegrableRestrictionProof

/-! # A regular connected parameter of a given discrete series -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped Classical InnerProductSpace
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {t : LieSubalgebra ℝ R.lieAlgebra}

section FullSlice
variable [m : MeasurableSpace R.zeroGroup] [bm : BorelSpace R.zeroGroup]
  (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] {δ : HilbertRepresentation.{v,w} G}

/-- The square-integrability assertion of a discrete series holds for the chosen
Borel structure and Haar measure. -/
theorem isDiscreteSeries_of_irreducibleDiscreteSeries (hd : R.IsIrreducibleDiscreteSeries δ) :
    IsDiscreteSeries R δ μ := by
  obtain ⟨m',bm',ν,hν,h⟩ := hd.2.2
  have he : m' = m := bm'.measurable_eq.trans bm.measurable_eq.symm
  subst m'
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  refine ⟨h.1, fun x hx y hy => ?_⟩
  rw [Measure.isMulLeftInvariant_eq_smul μ ν]
  exact (h.2 x hx y hy).smul_measure_nnreal

set_option maxHeartbeats 1400000 in
/-- Exhaustion by regular parameters on any fixed compact Cartan in a connected
real reductive group with full norm-one subgroup. -/
theorem exists_discreteSeriesParameter_fullSlice [ConnectedSpace G]
    (ht : R.IsCompactCartan t) (hi : δ.IsIrreducible) (hd : IsDiscreteSeries R δ μ) :
    ∃ lam, R.IsDiscreteSeriesOfParameter t lam μ δ := by
  let hI := R.isInnerType_of_connectedSpace
  let S := R.zeroReductive hI
  let e := (R.fullSliceEquiv (R.zeroGroup_eq_top_of_isCompactCartan ht)).symm
  let : ConnectedSpace R.zeroGroup := e.toHomeomorph.connectedSpace_iff.mp inferInstance
  have he (g : G) : S.toUnits (e g) = R.toUnits g := rfl
  have he' (g : R.zeroGroup) : R.toUnits (e.symm g) = S.toUnits g := rfl
  have hD : R.dagger = S.dagger := rfl
  let t' := R.subalgebraOfToUnitsEquiv S e he t
  have ht' := R.isCompactCartan_subalgebraOfToUnitsEquiv S e he t hD ht
  let E := R.zeroGroupEquivOfToUnitsEquiv S e
  let E' := S.zeroGroupEquivOfToUnitsEquiv R e.symm
  let μ' := μ.map E
  let δ' := δ.comapEquiv e.symm
  have hi' : δ'.IsIrreducible :=
    (δ.isIrreducible_comap_iff e.symm.toMonoidHom e.symm.continuous e.symm.surjective).mpr hi
  have hd' : IsDiscreteSeries S δ' μ' :=
    ⟨R.isUnitaryOnZeroGroup_comapEquiv_symm S e δ hd.1,
      R.hasLpCoefficients_comapEquiv_symm S e he δ hD hd.2⟩
  obtain ⟨lam',_,h⟩ := ((discreteSeriesParametrization R hI inferInstance)
    μ' (E.isHaarMeasure_map μ) t' ht').1 δ' hi' hd'
  have hm : μ'.map E' = μ := by
    rw [show μ' = μ.map E by rfl, Measure.map_map
      (show Measurable (E' : S.zeroGroup → R.zeroGroup) from E'.continuous.measurable)
      (show Measurable (E : R.zeroGroup → S.zeroGroup) from E.continuous.measurable),
      show E' ∘ E = id by rfl, Measure.map_id]
  have ht'' : S.subalgebraOfToUnitsEquiv R e.symm he' t' = t := by
    ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact hy
    · intro hx
      exact ⟨_,⟨x,hx,rfl⟩,rfl⟩
  have h' := S.isDiscreteSeriesOfParameter_toUnitsEquiv R e.symm he' δ' hD.symm h
  rw [hm] at h'
  rw [← ht'']
  exact ⟨_,h'⟩
end FullSlice

variable [MeasurableSpace G] [BorelSpace G]
local notation "H" => Subgroup.connectedComponentOfOne G
local notation "D" => R.identityComponent

/-- The parameter on the common Cartan comes from an embedded discrete series
of the identity component with the measure induced from the full slice. -/
def HasConnectedDiscreteSeriesParameter (h₀ : R.zeroGroup = ⊤) (μ : Measure R.zeroGroup)
    (δ : HilbertRepresentation.{v,w} G) (t : LieSubalgebra ℝ R.lieAlgebra)
    (lam : t →ₗ[ℝ] ℂ) : Prop :=
  ∃ σ : HilbertRepresentation.{v,w} H,
    (D).IsDiscreteSeriesOfParameter (R.identityComponentCartanSubalgebra t)
      (R.identityComponentCartanFormEquiv t lam) (R.componentSliceMeasure h₀ μ) σ ∧
    ∃ j : σ.Space →ₗᵢ[ℂ] δ.Space, ∀ (g : H) x, j (σ.action g x) = δ.action g (j x)

variable (h₀ : R.zeroGroup = ⊤) (μ : Measure R.zeroGroup) {δ : HilbertRepresentation.{v,w} G}

omit [BorelSpace G] in
theorem isRegularParameter_of_connectedDiscreteSeriesParameter (ht : R.IsCompactCartan t)
    {lam : t →ₗ[ℝ] ℂ} (hl : R.HasConnectedDiscreteSeriesParameter h₀ μ δ t lam) :
    R.IsRegularParameter t lam := by
  obtain ⟨σ,hσ,_⟩ := hl
  exact (R.isRegularParameter_identityComponentCartanFormEquiv_iff ht.1 lam).mp hσ.2.2.1

set_option maxHeartbeats 1400000 in
/-- A discrete series of the full group has a connected parameter on each
compact Cartan, for any chosen Haar measure on the full slice. -/
theorem exists_connectedDiscreteSeriesParameter [μ.IsHaarMeasure] (ht : R.IsCompactCartan t)
    (hd : R.IsIrreducibleDiscreteSeries δ) :
    ∃ lam, R.HasConnectedDiscreteSeriesParameter h₀ μ δ t lam := by
  let := R.secondCountableTopology
  let e := R.fullSliceEquiv h₀
  let ν := μ.map e
  let : ν.IsHaarMeasure := e.isHaarMeasure_map μ
  have hm : ν.comap (Subtype.val : R.zeroGroup → G) = μ := by
    have he : MeasurableEmbedding (e : R.zeroGroup → G) :=
      e.toHomeomorph.isOpenEmbedding.measurableEmbedding
    exact he.comap_map μ
  have hdμ := R.isDiscreteSeries_of_irreducibleDiscreteSeries μ hd
  rw [← hm] at hdμ
  obtain ⟨hu,hcoeff⟩ := (discreteSeriesHilbertCoefficients R inferInstance h₀ ν inferInstance δ hd.1).mp hdμ
  let : Finite (G ⧸ H) := (compactCartanIdentityComponent R).2.2.1
  obtain ⟨hν,V,hV,hv,hcont,hi,hu',hc⟩ := finiteIndexSquareIntegrableRestriction (E := δ.Space)
    H R.isOpen_connectedComponentOfOne ν inferInstance δ.action δ.continuous_action hu hd.1 hcoeff
  let : CompleteSpace V := hV.completeSpace_coe
  let σ : HilbertRepresentation.{v,w} H :=
    { Space := V
      action := invariantSubmoduleRepresentation (δ.action.comp (Subgroup.subtype H)) V hv
      continuous_action := hcont }
  have hs := R.lieSplitComponent_eq_bot_of_isCompactCartan ht
  let : (R.componentSliceMeasure h₀ μ).IsHaarMeasure := R.isHaarMeasure_componentSliceMeasure h₀ hs μ
  have hσ : IsDiscreteSeries D σ (R.componentSliceMeasure h₀ μ) :=
    (discreteSeriesHilbertCoefficients D inferInstance (R.component_zeroGroup_top_of_lieSplitComponent_eq_bot hs)
      (ν.comap (Subgroup.subtype H)) hν σ hi).mpr ⟨hu',hc⟩
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  obtain ⟨lam,h⟩ := (D).exists_discreteSeriesParameter_fullSlice (δ := σ) (R.componentSliceMeasure h₀ μ)
    (R.isCompactCartan_identityComponentCartanSubalgebra ht) hi hσ
  obtain ⟨lam₀,rfl⟩ := (R.identityComponentCartanFormEquiv t).surjective lam
  exact ⟨lam₀,σ,h,V.subtypeₗᵢ,fun _ _ => rfl⟩

end Langlands.RealReductive.RealReductiveGroup
