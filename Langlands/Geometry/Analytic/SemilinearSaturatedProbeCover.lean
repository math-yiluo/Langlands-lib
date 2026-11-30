import Langlands.Geometry.Analytic.SemilinearAffinoidProbeCover
import Langlands.Geometry.Analytic.SemilinearAffinoidProbeNormalization

/-! # Covering probes from contained saturated charts -/

noncomputable section

open CategoryTheory Set

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v z

namespace Langlands.Analytic.SpaceOverField.SemilinearAffinoidProbe

open CompleteUltrametricField
open CompatibleAtlasPresentation (localizationFunctor localizedSaturationFunctor saturationFunctor)

variable {K : CompleteUltrametricField.{u}} (A : K.CompatibleCategory.{u, v})

local notation "S" => saturationFunctor.obj A
local notation "F" => fixedFieldAnalyticInclusion K
local notation "E" => localizedSaturationFunctor (K := K.carrier)

/-- The normalized probe presents its actual chart domain in the
saturated localization. -/
def saturatedChartProbeComparison (i : (S).presentation.atlas.Index) :
    (E).obj (localizationFunctor.obj (saturatedChartProbe A i).atlas) ≅
      SaturatedAtlasPresentation.localizationFunctor.obj ((S).domain ((S).chartDomain i)) :=
  SaturatedAtlasPresentation.localizationFunctor.mapIso
    ((S).domain ((S).chartDomain i)).saturationIso

theorem saturatedChartProbeComparison_hom_comp (i : (S).presentation.atlas.Index) :
    (saturatedChartProbeComparison A i).hom ≫ (S).localizedDomainInclusion ((S).chartDomain i) =
      (E).map (saturatedChartProbe A i).inclusion :=
  (localizedSaturationFunctor_map_saturatedChartProbe_inclusion A i).symm

theorem underlyingMap_saturatedChartProbe_apply (i : (S).presentation.atlas.Index)
    (x : ((S).chartDomain i).carrier) :
    underlyingMap (saturatedChartProbe A i).arrow x = x.val := by
  change underlyingSpaceFunctor.map ((F).map (saturatedChartProbe A i).inclusion) x = x.val
  rw [underlyingSpaceFunctor_map_fixedFieldAnalyticInclusion,
    ← localizationFunctor_map_saturatedChartStrongInclusion,
    CompatibleAtlasPresentation.localizedSpaceFunctor_map]
  rfl

variable {i j : (saturationFunctor.obj A).presentation.atlas.Index}
  (h : range ((saturationFunctor.obj A).presentation.atlas.chart j) ⊆
    range ((saturationFunctor.obj A).presentation.atlas.chart i))

include h in
private theorem chartDomain_points_into :
    ∀ y : SaturatedAtlasPresentation.localizedSpaceFunctor.obj
      (SaturatedAtlasPresentation.localizationFunctor.obj ((S).domain ((S).chartDomain j))),
      SaturatedAtlasPresentation.localizedSpaceFunctor.map
        ((S).localizedDomainInclusion ((S).chartDomain j)) y ∈ ((S).chartDomain i).carrier := by
  intro y
  rw [(S).localizedSpaceFunctor_map_localizedDomainInclusion]
  exact h y.property

private def saturatedChartLocalMap :=
  SaturatedAtlasPresentation.domainLift ((S).chartDomain i)
    ((S).localizedDomainInclusion ((S).chartDomain j)) (chartDomain_points_into A h)

/-- The actual normalized probe map for inclusion of two saturated charts. -/
def saturatedChartSubprobeMap :
    (saturatedChartProbe A j).topPresentation.overField ⟶
      (saturatedChartProbe A i).topPresentation.overField :=
  (F).map ((E).preimage ((saturatedChartProbeComparison A j).hom ≫
    saturatedChartLocalMap A h ≫ (saturatedChartProbeComparison A i).inv))

theorem saturatedChartSubprobeMap_comp :
    saturatedChartSubprobeMap A h ≫ (saturatedChartProbe A i).arrow =
      (saturatedChartProbe A j).arrow := by
  change (F).map _ ≫ (F).map _ = (F).map _
  rw [← Functor.map_comp]
  apply congrArg (fun f => (F).map f)
  apply (E).map_injective
  rw [Functor.map_comp, Functor.map_preimage, ← saturatedChartProbeComparison_hom_comp A i,
    ← saturatedChartProbeComparison_hom_comp A j]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hl : saturatedChartLocalMap A h ≫ (S).localizedDomainInclusion ((S).chartDomain i) =
      (S).localizedDomainInclusion ((S).chartDomain j) :=
    SaturatedAtlasPresentation.domainLift_comp
      (X := SaturatedAtlasPresentation.localizationFunctor.obj (S)) ((S).chartDomain i)
      ((S).localizedDomainInclusion ((S).chartDomain j)) (chartDomain_points_into A h)
  exact congrArg (fun f => (saturatedChartProbeComparison A j).hom ≫ f) hl

theorem underlyingMap_saturatedChartSubprobeMap_apply (x : ((S).chartDomain j).carrier) :
    (show ((S).chartDomain i).carrier from underlyingMap (saturatedChartSubprobeMap A h) x).val =
      x.val := by
  have hcomp := congrArg (fun f => underlyingSpaceFunctor.map f) (saturatedChartSubprobeMap_comp A h)
  rw [Functor.map_comp] at hcomp
  have hp := congrArg (fun f : _ ⟶ underlyingSpaceFunctor.obj (withField K (localizationFunctor.obj A)) =>
    f x) hcomp
  change underlyingMap (saturatedChartProbe A i).arrow (underlyingMap (saturatedChartSubprobeMap A h) x) =
    underlyingMap (saturatedChartProbe A j).arrow x at hp
  simpa only [underlyingMap_saturatedChartProbe_apply] using hp

/-- Charts contained in a parent chart and covering its range give an
actual covering family of normalized analytic probes. -/
def saturatedChartCover {I : Type z} (j : I → (S).presentation.atlas.Index)
    (hs : ∀ k, range ((S).presentation.atlas.chart (j k)) ⊆ range ((S).presentation.atlas.chart i))
    (hc : range ((S).presentation.atlas.chart i) ⊆ ⋃ k, range ((S).presentation.atlas.chart (j k))) :
    Cover (saturatedChartProbe A i) I where
  obj k := saturatedChartProbe A (j k)
  inclusion k := saturatedChartSubprobeMap A (hs k)
  comm k := saturatedChartSubprobeMap_comp A (hs k)
  jointly_surjective x := by
    let x' : ((S).chartDomain i).carrier := x
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hc x'.property)
    refine ⟨k, ⟨x'.val, hk⟩, ?_⟩
    exact Subtype.ext (underlyingMap_saturatedChartSubprobeMap_apply A (hs k) ⟨x'.val, hk⟩)

end Langlands.Analytic.SpaceOverField.SemilinearAffinoidProbe
