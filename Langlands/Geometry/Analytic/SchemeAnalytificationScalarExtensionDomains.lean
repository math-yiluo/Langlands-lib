import Langlands.Geometry.Analytic.GroundFieldExtensionDomainEmbeddings
import Langlands.Geometry.Analytic.GroundFieldExtensionTopChartPullbacks
import Langlands.Geometry.Analytic.SchemeAnalytificationChartScalarExtension

/-! # Matching the analytic domain covers for scheme scalar extension -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Set

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Analytic.SchemeAnalytification.Localized

open AffineAnalytification SaturatedAtlasPresentation
open AffinoidAtlasPresentation.GroundFieldExtension
open IndexedAffinoidAtlas.GroundFieldExtension (projection continuous_projection)
open Langlands.Geometry.EtaleGaloisAction (baseChange)

variable (K L : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
  {X : Scheme} (f : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f]

local notation "fL" => baseChangedStructure (K := L) f
local notation "Uₗ" U => baseChangedChart (K := L) f U

/-- The extended saturated presentation of the original scheme analytification. -/
abbrev scalarExtendedModel : SaturatedAtlasPresentation.{0, 0, 0} L :=
  (saturatedFunctor K L).obj (model K f)

private theorem isOpen_chartDomain (U : X.affineOpens) : IsOpen (chartDomain K f U).carrier :=
  (OpenGluing.isOpenEmbedding_ι K f U).isOpen_range

/-- The preimage of the original affine analytic domain in the extended model. -/
def scalarExtendedChart (U : X.affineOpens) : (scalarExtendedModel K L f).AnalyticDomain :=
  extendedOpenDomain K L (model K f) (chartDomain K f U) (isOpen_chartDomain K f U)

/-- The analytification of the algebraic preimage as a domain of the base-changed
 scheme analytification. -/
abbrev baseChangedAnalyticChart (U : X.affineOpens) : (model L fL).AnalyticDomain :=
  chartDomain L fL (Uₗ U)

theorem scalarExtendedChart_mono {U V : X.affineOpens} (h : (U : X.Opens) ≤ V) :
    scalarExtendedChart K L f U ≤ scalarExtendedChart K L f V := by
  change projection K L (model K f).presentation.atlas ⁻¹' (chartDomain K f U).carrier ⊆
    projection K L (model K f).presentation.atlas ⁻¹' (chartDomain K f V).carrier
  exact Set.preimage_mono (chartDomain_mono K f h)

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem baseChangedAnalyticChart_mono {U V : X.affineOpens} (h : (U : X.Opens) ≤ V) :
    baseChangedAnalyticChart K L f U ≤ baseChangedAnalyticChart K L f V :=
  chartDomain_mono L fL ((baseProjection (K := L) f).preimage_mono h)

theorem scalarExtendedChart_inter [IsSeparated f] (U V : X.affineOpens) :
    scalarExtendedChart K L f (SpaceAnalytification.chartIntersection K f U V) =
      scalarExtendedChart K L f U ⊓ scalarExtendedChart K L f V := by
  apply SetLike.coe_injective
  change projection K L (model K f).presentation.atlas ⁻¹'
      (chartDomain K f (SpaceAnalytification.chartIntersection K f U V)).carrier =
    (scalarExtendedChart K L f U).carrier ∩ (scalarExtendedChart K L f V).carrier
  rw [chartDomain_inter]
  rfl

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem baseChangedAnalyticChart_inter [IsSeparated f] (U V : X.affineOpens) :
    baseChangedAnalyticChart K L f (SpaceAnalytification.chartIntersection K f U V) =
      baseChangedAnalyticChart K L f U ⊓ baseChangedAnalyticChart K L f V := by
  apply SetLike.coe_injective
  change (chartDomain L fL (Uₗ (SpaceAnalytification.chartIntersection K f U V))).carrier =
    (chartDomain L fL (Uₗ U)).carrier ∩ (chartDomain L fL (Uₗ V)).carrier
  rw [chartDomain_carrier, chartDomain_carrier, chartDomain_carrier]
  rfl

private theorem locallyRefines_univ_of_open_cover {T I : Type} [TopologicalSpace T]
    (D : I → Set T) (hOpen : ∀ i, IsOpen (D i)) (hCover : ∀ x, ∃ i, x ∈ D i) :
    AtlasTopology.LocallyRefines (Set.range D) {Set.univ} := by
  rintro _ rfl x _
  obtain ⟨i, hi⟩ := hCover x
  refine ⟨{D i}, Set.finite_singleton _, Set.singleton_subset_iff.mpr ⟨i, rfl⟩, ?_, ?_⟩
  · rintro _ rfl
    exact ⟨Set.subset_univ _, hi⟩
  · rw [Set.sUnion_singleton, nhdsWithin_univ]
    exact (hOpen i).mem_nhds hi

/-- An affine open cover of the scheme gives a cover by the extended chart domains. -/
theorem scalarExtendedChart_cover_of_cover {I : Type} (U : I → X.affineOpens)
    (hCover : ∀ x : X, ∃ i, x ∈ (U i : X.Opens)) :
    AtlasTopology.LocallyRefines (Set.range fun i => (scalarExtendedChart K L f (U i)).carrier)
      {Set.univ} := by
  apply locallyRefines_univ_of_open_cover
  · intro i
    exact (isOpen_chartDomain K f (U i)).preimage (continuous_projection K L (model K f).presentation.atlas)
  · intro x
    obtain ⟨i, hi⟩ := hCover (center K f (projection K L (model K f).presentation.atlas x))
    refine ⟨i, ?_⟩
    change projection K L (model K f).presentation.atlas x ∈ (chartDomain K f (U i)).carrier
    rw [chartDomain_carrier]
    exact hi

theorem scalarExtendedChart_cover :
    AtlasTopology.LocallyRefines (Set.range fun U => (scalarExtendedChart K L f U).carrier)
      {Set.univ} := by
  apply scalarExtendedChart_cover_of_cover K L f id
  intro x
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, _⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hx⟩

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem baseChangedAnalyticChart_cover :
    AtlasTopology.LocallyRefines (Set.range fun U => (baseChangedAnalyticChart K L f U).carrier)
      {Set.univ} := by
  apply locallyRefines_univ_of_open_cover
  · intro U
    exact isOpen_chartDomain L fL (Uₗ U)
  · intro x
    obtain ⟨U, hx⟩ := baseChangedChart_covers f (center L fL x)
    exact ⟨U, (Set.ext_iff.mp (chartDomain_carrier L fL (Uₗ U)) x).mpr hx⟩

/-- The extended affine model as the projection preimage domain. -/
def scalarExtendedChartIso (U : X.affineOpens) :
    (localizedFunctor K L).obj (localized K (chartPresentation K f U)) ≅
      localizationFunctor.obj ((scalarExtendedModel K L f).domain (scalarExtendedChart K L f U)) :=
  (localizedFunctor K L).mapIso (chartIso K f U) ≪≫
    extendedOpenDomainIso K L (model K f) (chartDomain K f U) (isOpen_chartDomain K f U)

@[reassoc]
theorem scalarExtendedChartIso_hom_inclusion (U : X.affineOpens) :
    (scalarExtendedChartIso K L f U).hom ≫
      (scalarExtendedModel K L f).localizedDomainInclusion (scalarExtendedChart K L f U) =
    (localizedFunctor K L).map (chartInclusion K f U) := by
  change ((localizedFunctor K L).map (chartIso K f U).hom ≫
      (extendedOpenDomainIso K L (model K f) (chartDomain K f U) (isOpen_chartDomain K f U)).hom) ≫
        (scalarExtendedModel K L f).localizedDomainInclusion (scalarExtendedChart K L f U) =
    (localizedFunctor K L).map (chartInclusion K f U)
  rw [Category.assoc]
  exact (congrArg ((localizedFunctor K L).map (chartIso K f U).hom ≫ ·)
    (extendedOpenDomainIso_hom_inclusion K L (model K f) (chartDomain K f U)
      (isOpen_chartDomain K f U))).trans
    ((localizedFunctor K L).map_comp (chartIso K f U).hom
      ((model K f).localizedDomainInclusion (chartDomain K f U))).symm

private theorem scalarExtendedChartIso_restriction {U V : X.affineOpens} (h : (U : X.Opens) ≤ V) :
    (localizedFunctor K L).map (affineRestriction K f h) ≫ (scalarExtendedChartIso K L f V).hom =
      (scalarExtendedChartIso K L f U).hom ≫ localizedDomainMap (scalarExtendedChart_mono K L f h) := by
  apply (cancel_mono ((scalarExtendedModel K L f).localizedDomainInclusion
    (scalarExtendedChart K L f V))).mp
  rw [Category.assoc, scalarExtendedChartIso_hom_inclusion, Category.assoc,
    localizedDomainMap_inclusion, scalarExtendedChartIso_hom_inclusion,
    ← Functor.map_comp, affineRestriction_chartInclusion]

/-- The extended affine model as the domain of the base-changed affine open. -/
def baseChangedAnalyticChartIso (U : X.affineOpens) :
    (localizedFunctor K L).obj (localized K (chartPresentation K f U)) ≅
      localizationFunctor.obj ((model L fL).domain (baseChangedAnalyticChart K L f U)) :=
  chartScalarExtensionIso K L f U ≪≫ chartIso L fL (Uₗ U)

@[reassoc]
theorem baseChangedAnalyticChartIso_hom_inclusion (U : X.affineOpens) :
    (baseChangedAnalyticChartIso K L f U).hom ≫
        (model L fL).localizedDomainInclusion (baseChangedAnalyticChart K L f U) =
      (chartScalarExtensionIso K L f U).hom ≫ chartInclusion L fL (Uₗ U) := rfl

private theorem baseChangedAnalyticChartIso_restriction {U V : X.affineOpens} (h : (U : X.Opens) ≤ V) :
    (localizedFunctor K L).map (affineRestriction K f h) ≫ (baseChangedAnalyticChartIso K L f V).hom =
      (baseChangedAnalyticChartIso K L f U).hom ≫
        localizedDomainMap (baseChangedAnalyticChart_mono K L f h) := by
  change (localizedFunctor K L).map (affineRestriction K f h) ≫
      ((chartScalarExtensionIso K L f V).hom ≫ (chartIso L fL (Uₗ V)).hom) =
    ((chartScalarExtensionIso K L f U).hom ≫ (chartIso L fL (Uₗ U)).hom) ≫
      localizedDomainMap (baseChangedAnalyticChart_mono K L f h)
  rw [← Category.assoc, chartScalarExtensionIso_restriction, Category.assoc,
    affineRestriction_chartIso, Category.assoc]

/-- The common extended affine model identifies the two analytic domains. -/
def scalarExtensionChartDomainIso (U : X.affineOpens) :
    localizationFunctor.obj ((scalarExtendedModel K L f).domain (scalarExtendedChart K L f U)) ≅
      localizationFunctor.obj ((model L fL).domain (baseChangedAnalyticChart K L f U)) :=
  (scalarExtendedChartIso K L f U).symm ≪≫ baseChangedAnalyticChartIso K L f U

@[reassoc]
theorem scalarExtendedChartIso_hom_domainIso (U : X.affineOpens) :
    (scalarExtendedChartIso K L f U).hom ≫ (scalarExtensionChartDomainIso K L f U).hom =
      (baseChangedAnalyticChartIso K L f U).hom := by
  simp [scalarExtensionChartDomainIso]

theorem scalarExtensionChartDomainIso_naturality {U V : X.affineOpens} (h : (U : X.Opens) ≤ V) :
    localizedDomainMap (scalarExtendedChart_mono K L f h) ≫ (scalarExtensionChartDomainIso K L f V).hom =
      (scalarExtensionChartDomainIso K L f U).hom ≫
        localizedDomainMap (baseChangedAnalyticChart_mono K L f h) := by
  apply (cancel_epi (scalarExtendedChartIso K L f U).hom).mp
  rw [← Category.assoc, ← scalarExtendedChartIso_restriction K L f h, Category.assoc,
    scalarExtendedChartIso_hom_domainIso, baseChangedAnalyticChartIso_restriction,
    ← Category.assoc, scalarExtendedChartIso_hom_domainIso]

end Langlands.Analytic.SchemeAnalytification.Localized
