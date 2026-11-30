import Langlands.Geometry.Analytic.GroundFieldExtensionDomainEmbeddings
import Langlands.Geometry.Analytic.GroundFieldExtensionEquivariantFunctor
import Langlands.Geometry.Analytic.SemilinearAffinoidProbeNormalization
import Langlands.Geometry.Analytic.StrongDomainEmbeddingComposition

/-! # Transport of affinoid probes back along an isomorphic ground field -/

noncomputable section

open CategoryTheory Set

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Analytic.SpaceOverField

open CompleteUltrametricField
open CompatibleAtlasPresentation
  (localizationFunctor localizedObjectEquiv localizedSaturationFunctor saturationFunctor)
open AffinoidAtlasPresentation.GroundFieldExtension.CompleteField
  (compatibleExtend compatibleExtendComp compatibleExtendId)

variable {K L : CompleteUltrametricField.{u}} (e : K ⟶ L) [IsIso e]

local notation "Q" => localizationFunctor
local notation "S" => saturationFunctor
local notation "R" => localizedSaturationFunctor
local notation "d" => CategoryTheory.inv e

private def inverseExtensionMap (X : K.CompatibleAnalyticCategory.{u, v}) :
    (localizedExtend.{u, v} d).obj ((localizedExtend.{u, v} e).obj X) ⟶ X :=
  (localizedExtendComp e d).inv.app X ≫
    eqToHom (congrArg (fun k => (localizedExtend.{u, v} k).obj X) (IsIso.hom_inv_id e)) ≫
    (localizedExtendId K).hom.app X

private def inverseExtensionStrong (A : K.CompatibleCategory.{u, v}) :
    (compatibleExtend.{u, v} d).obj ((compatibleExtend.{u, v} e).obj A) ⟶ A :=
  (compatibleExtendComp e d).inv.app A ≫
    eqToHom (congrArg (fun k => (compatibleExtend.{u, v} k).obj A) (IsIso.hom_inv_id e)) ≫
    (compatibleExtendId K).app A

set_option maxHeartbeats 700000 in
private theorem inverseExtensionMap_eq_map (A : K.CompatibleCategory.{u, v}) :
    inverseExtensionMap e ((Q).obj A) = (Q).map (inverseExtensionStrong e A) := by
  have hcomp : (localizedExtendComp e d).inv.app ((Q).obj A) =
      (Q).map ((compatibleExtendComp e d).inv.app A) := by
    apply (cancel_epi ((localizedExtendComp e d).hom.app ((Q).obj A))).mp
    rw [Iso.hom_inv_id_app, localizedExtendComp_hom_app, ← Functor.map_comp,
      Iso.hom_inv_id_app]
    exact ((Q).map_id ((compatibleExtend (e ≫ d)).obj A)).symm
  rw [inverseExtensionMap, inverseExtensionStrong, hcomp, localizedExtendId_hom_app,
    Functor.map_comp, Functor.map_comp, eqToHom_map]

private theorem isQuasiIso_inverseExtensionStrong (A : K.CompatibleCategory.{u, v}) :
    (inverseExtensionStrong e A).toStrongHom.IsQuasiIso := by
  have hi := CompatibleAtlasPresentation.isQuasiIso_of_isIso
    ((compatibleExtendComp.{u, v} e d).inv.app A)
  have ht := CompatibleAtlasPresentation.isQuasiIso_of_isIso
    (eqToHom (congrArg (fun k => (compatibleExtend.{u, v} k).obj A) (IsIso.hom_inv_id e)))
  have hu := IndexedAffinoidAtlas.GroundFieldExtension.unitCompatibleMap_isQuasiIso K A.presentation
  exact AffinoidAtlasPresentation.CompatibleStrongHom.isQuasiIso_comp hi
    (AffinoidAtlasPresentation.CompatibleStrongHom.isQuasiIso_comp ht hu)

set_option maxHeartbeats 800000 in
private theorem fixedFieldAnalyticInclusion_map_inverseExtensionMap
    (X : K.CompatibleAnalyticCategory.{u, v}) :
    (fixedFieldAnalyticInclusion K).map (inverseExtensionMap e X) =
      scalarExtensionArrow (withField L ((localizedExtend e).obj X)) d ≫
        scalarExtensionArrow (withField K X) e := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _
    (congrArg Quiver.Hom.op (IsIso.hom_inv_id e).symm) ?_
  change inverseExtensionMap e X ≫ (localizedExtendId K).inv.app X =
    (𝟙 _ ≫ (localizedExtend d).map (𝟙 ((localizedExtend e).obj X)) ≫
      (localizedExtendComp e d).inv.app X) ≫ eqToHom _
  simp only [inverseExtensionMap, Category.assoc, Iso.hom_inv_id_app,
    Category.id_comp, Category.comp_id]
  let c := (localizedExtendComp e d).inv.app X
  let r := eqToHom (congrArg (fun k => (localizedExtend.{u, v} k).obj X) (IsIso.hom_inv_id e))
  have h := (localizedExtend d).map_id ((localizedExtend e).obj X)
  exact (Category.id_comp (c ≫ r)).symm.trans (congrArg (fun a => a ≫ c ≫ r) h.symm)

namespace SemilinearAffinoidProbe

open AffinoidAtlasPresentation
open IndexedAffinoidAtlas.GroundFieldExtension (range_chart_subset_iff)

private theorem saturatedChartStrongInclusion_isDomainEmbedding
    (A : K.CompatibleCategory.{u, v}) (i : ((S).obj A).presentation.atlas.Index) :
    (saturatedChartStrongInclusion A i).toStrongHom.IsDomainEmbedding := by
  let D := ((S).obj A).domain (((S).obj A).chartDomain i)
  let f := D.saturationIso.hom
  let g := ((S).obj A).domainInclusion (((S).obj A).chartDomain i)
  have hf := SaturatedAtlasPresentation.isQuasiIso_of_isIso f
  have hg := ((S).obj A).domainInclusion_isDomainEmbedding (((S).obj A).chartDomain i)
  have hfg : (f ≫ g).IsDomainEmbedding :=
    StrongHom.IsDomainEmbedding.saturatedComp ⟨hf.1.isEmbedding, hf.2⟩ hg
      (SaturatedAtlasPresentation.ofSaturation D.presentation).hasAllLocalDomains D.hasAllLocalDomains
  exact hfg.originalRestriction

private theorem isAffinoidDomainEmbedding_of_strong
    {A B : K.CompatibleCategory.{u, v}} (f : A ⟶ B)
    (hf : f.toStrongHom.IsDomainEmbedding) (i : A.presentation.atlas.Index)
    (hi : ∀ j, range (A.presentation.atlas.chart j) ⊆ range (A.presentation.atlas.chart i)) :
    SaturatedAtlasPresentation.IsAffinoidDomainEmbedding ((R).map ((Q).map f)) := by
  rw [CompatibleAtlasPresentation.localizedSaturationFunctor_map]
  let t := A.presentation.atlas.originalSaturatedIndex i
  have htop : range (A.presentation.atlas.chart i) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨j, hj⟩ := A.presentation.atlas.exists_mem_range_chart x
    exact hi j hj
  have ht (j : ((S).obj A).presentation.atlas.Index) :
      range (((S).obj A).presentation.atlas.chart j) ⊆
        range (((S).obj A).presentation.atlas.chart t) := by
    change _ ⊆ range (A.presentation.atlas.saturatedAtlas.chart t)
    rw [A.presentation.atlas.saturatedAtlas_original_range, htop]
    exact subset_univ _
  exact SaturatedAtlasPresentation.isAffinoidDomainEmbedding_map_of_greatestChart
    ((S).map f) (hf.saturationExtension f.coherent) t ht

set_option maxHeartbeats 900000 in
private theorem isAffinoidDomainEmbedding_inverseExtensionMap
    {X : K.CompatibleAnalyticCategory.{u, v}}
    (U : SemilinearAffinoidProbe (withField L ((localizedExtend e).obj X))) :
    SaturatedAtlasPresentation.IsAffinoidDomainEmbedding
      ((R).map ((localizedExtend d).map U.inclusion ≫ inverseExtensionMap e X)) := by
  revert U
  obtain ⟨A, rfl⟩ := (localizedObjectEquiv (K := K.carrier)).surjective X
  intro U
  let B := (compatibleExtend e).obj A
  change SemilinearAffinoidProbe (withField L ((Q).obj B)) at U
  change SaturatedAtlasPresentation.IsAffinoidDomainEmbedding
    ((R).map ((localizedExtend d).map U.inclusion ≫ inverseExtensionMap e ((Q).obj A)))
  obtain ⟨i, b, hb⟩ := exists_iso_saturatedChartProbe B U
  let V := saturatedChartProbe B i
  let f := saturatedChartStrongInclusion B i
  have hUf : U.inclusion = b.hom ≫ (Q).map f := by
    rw [localizationFunctor_map_saturatedChartStrongInclusion]
    apply (fixedFieldAnalyticInclusion L).map_injective
    rw [Functor.map_comp]
    exact hb.symm
  let g := (compatibleExtend d).map f
  let h := inverseExtensionStrong e A
  let : NormedAlgebra L K := (CategoryTheory.inv e).normedAlgebra
  have hg : g.toStrongHom.IsDomainEmbedding :=
    AffinoidAtlasPresentation.GroundFieldExtension.compatibleMap_isDomainEmbedding L K f
      (saturatedChartStrongInclusion_isDomainEmbedding B i)
  have hh := isQuasiIso_inverseExtensionStrong e A
  have hgh := AffinoidAtlasPresentation.CompatibleStrongHom.isDomainEmbedding_comp hg
    (show h.toStrongHom.IsDomainEmbedding from ⟨hh.1.isEmbedding, hh.2⟩)
  have hj := isAffinoidDomainEmbedding_of_strong (g ≫ h) hgh V.chart
    (fun j => (range_chart_subset_iff L K V.atlas.presentation.atlas j V.chart).2 (V.contains j))
  have hm : (localizedExtend d).map U.inclusion ≫ inverseExtensionMap e ((Q).obj A) =
      (localizedExtend d).map b.hom ≫ (Q).map (g ≫ h) := by
    rw [hUf, Functor.map_comp, Category.assoc, localizedExtend_map, inverseExtensionMap_eq_map,
      Functor.map_comp]
  rw [hm, Functor.map_comp]
  exact hj.iso_comp ((R).mapIso ((localizedExtend d).mapIso b))

variable {X : K.CompatibleAnalyticCategory.{u, v}}
  (U : SemilinearAffinoidProbe (withField L ((localizedExtend e).obj X)))

/-- Extend a probe on the scalar-extended space back along the inverse field
isomorphism. It has the original probe's chart index in the inverse extension. -/
def inverseScalarExtensionProbe : SemilinearAffinoidProbe (withField K X) where
  atlas := (compatibleExtend d).obj U.atlas
  chart := U.chart
  contains j :=
    letI := (CategoryTheory.inv e).normedAlgebra
    (range_chart_subset_iff L K U.atlas.presentation.atlas j U.chart).2 (U.contains j)
  inclusion := (localizedExtend d).map U.inclusion ≫ inverseExtensionMap e X
  isAffinoidDomain := isAffinoidDomainEmbedding_inverseExtensionMap e U

/-- The inverse scalar extension of the probe projects isomorphically to
the given probe, with field component the inverse of the extension. -/
def inverseScalarExtensionProbeIso :
    withField K ((Q).obj (inverseScalarExtensionProbe e U).atlas) ≅
      withField L ((Q).obj U.atlas) :=
  scalarExtensionIso (withField L ((Q).obj U.atlas)) d

/-- The probe comparison commutes with the analytic inclusions and the
scalar projection of the ambient space. -/
theorem inverseScalarExtensionProbe_comm :
    (inverseScalarExtensionProbeIso e U).hom ≫ U.arrow ≫
        (scalarExtensionIso (withField K X) e).hom =
      (inverseScalarExtensionProbe e U).arrow := by
  change scalarExtensionArrow (withField L ((Q).obj U.atlas)) d ≫ U.arrow ≫
      scalarExtensionArrow (withField K X) e =
    (fixedFieldAnalyticInclusion K).map ((localizedExtend d).map U.inclusion ≫
      inverseExtensionMap e X)
  rw [← Category.assoc, ← scalarExtendedFunctor_projection d U.inclusion, Category.assoc,
    Functor.map_comp, fixedFieldAnalyticInclusion_map_inverseExtensionMap e X]
  rfl

end SemilinearAffinoidProbe

end Langlands.Analytic.SpaceOverField
