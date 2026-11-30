import Langlands.Geometry.Analytic.AffinoidTestSectionValues
import Langlands.Geometry.Analytic.ChartActionRestriction
import Langlands.Geometry.Analytic.FiniteChartHausdorffComparison

/-! # Compatibility of the test sections with the original chart restrictions -/

noncomputable section

open CategoryTheory Set

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Analytic

open SpaceOverField
open CompleteUltrametricField
open CompatibleAtlasPresentation (localizationFunctor localizedSaturationFunctor saturationFunctor)

namespace TopChartPresentation

open AffinoidAtlasPresentation
open AffinoidAtlasPresentation.GroundFieldExtension.CompleteField (compatibleExtendId)
open IndexedAffinoidAtlas.GroundFieldExtension (projection_image_chart unitCompatibleMap_pullback_same)
open PresentedAffinoidAlgebra.GroundFieldExtension (iota unitEquiv_apply)

variable {K : CompleteUltrametricField.{u}}
  (P T : TopChartPresentation.{u, max u v, max u v} K)

private theorem fieldChangingRepresentative_comp_unit (f : P.compatibleObject ⟶ T.compatibleObject) :
    P.fieldChangingRepresentative T ((fixedFieldAnalyticInclusion K).map (localizationFunctor.map f)) ≫
      (compatibleExtendId K).app T.compatibleObject = f := by
  let m := (fixedFieldAnalyticInclusion K).map (localizationFunctor.map f)
  let r := P.fieldChangingRepresentative T m
  have hr : localizationFunctor.map r = localizationFunctor.map f ≫
      (localizedExtendId K).inv.app (localizationFunctor.obj T.compatibleObject) :=
    P.localizationFunctor_map_fieldChangingRepresentative T m
  apply (greatestTargetHomEquiv T.topChart T.top_contains).injective
  simp only [greatestTargetHomEquiv_apply, Functor.map_comp]
  rw [hr, ← localizedExtendId_hom_app, Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

set_option maxHeartbeats 1600000 in
/-- On an actual fixed-field compatible map, the field-changing pullback
is the original bounded greatest-chart pullback. -/
theorem fieldChangingPullback_fixedField_map (f : P.compatibleObject ⟶ T.compatibleObject) :
    P.fieldChangingPullback T ((fixedFieldAnalyticInclusion K).map (localizationFunctor.map f)) =
    (f.toStrongHom.pullbackAtTop T.topChart T.top_contains P.topChart).toBoundedRingHom := by
  let : NormedAlgebra K K := (𝟙 K : K ⟶ K).normedAlgebra
  let m := (fixedFieldAnalyticInclusion K).map (localizationFunctor.map f)
  let E := T.extendTop (𝟙 K)
  let r : P.compatibleObject ⟶ E.compatibleObject := P.fieldChangingRepresentative T m
  let q : E.compatibleObject ⟶ T.compatibleObject := (compatibleExtendId K).app T.compatibleObject
  have hq : q.baseMap '' range (E.presentation.atlas.chart E.topChart) ⊆
      range (T.presentation.atlas.chart T.topChart) :=
    (projection_image_chart K K T.presentation.atlas T.topChart).le
  have hr' := r.toStrongHom.image_chart_top E.topChart E.top_contains P.topChart
  let p := r.toStrongHom.pullbackAtTop E.topChart E.top_contains P.topChart
  let t := q.pullback E.topChart T.topChart hq
  have hc : (r ≫ q).toStrongHom.pullbackAtTop T.topChart T.top_contains P.topChart =
      p.comp t :=
    CompatibleStrongHom.comp_pullback r q P.topChart E.topChart T.topChart hr' hq _
  have hu (b : T.topAlgebra) : t b = iota K K T.topAlgebra b := by
    have hu := unitCompatibleMap_pullback_same K T.presentation T.topChart hq
    change t =
      (PresentedAffinoidAlgebra.GroundFieldExtension.unitEquiv K T.topAlgebra).toBoundedAlgHom at hu
    rw [hu]
    exact unitEquiv_apply _ _ _
  apply BoundedRingHom.ext
  intro b
  change p (iota K K T.topAlgebra b) = f.toStrongHom.pullbackAtTop T.topChart T.top_contains P.topChart b
  calc
    _ = p (t b) := congrArg (fun y : E.topAlgebra => p y) (hu b).symm
    _ = (r ≫ q).toStrongHom.pullbackAtTop T.topChart T.top_contains P.topChart b :=
      congrArg (fun a : BoundedAlgHom K T.topAlgebra P.topAlgebra => a b) hc.symm
    _ = _ := congrArg (fun g : P.compatibleObject ⟶ T.compatibleObject =>
      g.toStrongHom.pullbackAtTop T.topChart T.top_contains P.topChart b)
        (fieldChangingRepresentative_comp_unit P T f)

end TopChartPresentation

namespace SpaceOverField.AffinoidTestSections

open SemilinearAffinoidProbe
open SaturatedAtlasPresentation (chartDomainInclusion chartDomainInclusion_comp)

variable {K : CompleteUltrametricField.{u}} (A : K.CompatibleCategory.{u, v})

private abbrev sat : SaturatedAtlasPresentation.{u, max u v, max u v} K := saturationFunctor.obj A
private abbrev ambient : SpaceOverField.{u, v} := withField K (localizationFunctor.obj A)

variable {i j : (sat A).presentation.atlas.Index}
  (h : range ((sat A).presentation.atlas.chart i) ⊆ range ((sat A).presentation.atlas.chart j))

private abbrev relativeMap :
    (saturatedChartProbe A i).atlas ⟶ (saturatedChartProbe A j).atlas :=
  SaturatedAtlasPresentation.compatibleFunctor.map
    ((sat A).domainMap (D := (sat A).chartDomain i) (E := (sat A).chartDomain j) h)

set_option maxHeartbeats 800000 in
private theorem fixedField_map_relativeMap :
    (fixedFieldAnalyticInclusion K).map (localizationFunctor.map (relativeMap A h)) =
      saturatedChartSubprobeMap A h := by
  let V := saturatedChartProbe A i
  let U := saturatedChartProbe A j
  let F := fixedFieldAnalyticInclusion K
  let E := localizedSaturationFunctor (K := K.carrier)
  let L := SaturatedAtlasPresentation.localizationFunctor (K := K.carrier)
  let f := (sat A).domainMap (D := (sat A).chartDomain i) (E := (sat A).chartDomain j) h
  let α := saturatedChartProbeComparison A i
  let β := saturatedChartProbeComparison A j
  have := U.mono_arrow
  apply (cancel_mono U.arrow).mp
  rw [saturatedChartSubprobeMap_comp]
  change F.map (localizationFunctor.map (relativeMap A h)) ≫ F.map U.inclusion = F.map V.inclusion
  rw [← F.map_comp]
  apply congrArg F.map
  apply E.map_injective
  rw [Functor.map_comp, CompatibleAtlasPresentation.localizedSaturationFunctor_map,
    ← saturatedChartProbeComparison_hom_comp A j, ← saturatedChartProbeComparison_hom_comp A i]
  have hn := (SaturatedAtlasPresentation.saturationComparisonNatIso (K := K.carrier)).hom.naturality f
  change (saturationFunctor.map (relativeMap A h)) ≫ ((sat A).domain ((sat A).chartDomain j)).saturationIso.hom =
    ((sat A).domain ((sat A).chartDomain i)).saturationIso.hom ≫ f at hn
  have hc := congrArg L.map hn
  rw [Functor.map_comp, Functor.map_comp] at hc
  change L.map (saturationFunctor.map (relativeMap A h)) ≫ β.hom = α.hom ≫ L.map f at hc
  rw [← Category.assoc, hc, Category.assoc]
  exact congrArg (fun k => α.hom ≫ k)
    (chartDomainInclusion_comp (X := L.obj (sat A)) i j h)

/-- Evaluation on a smaller saturated chart is the bounded restriction
of the test section on every containing chart. -/
theorem eval_saturatedChartTest_restriction (s : AffinoidTestSections (ambient A)) :
    (sat A).presentation.atlas.restriction i j h (eval (saturatedChartTest A j) s) =
      eval (saturatedChartTest A i) s := by
  let P := saturatedChartTest A i
  let T := saturatedChartTest A j
  let F := fixedFieldAnalyticInclusion K
  have he := eval_comp P T ⟨saturatedChartSubprobeMap A h, saturatedChartSubprobeMap_comp A h⟩ s
  change P.presentation.fieldChangingPullback T.presentation (saturatedChartSubprobeMap A h) (eval T s) =
    eval P s at he
  rw [← fixedField_map_relativeMap A h] at he
  have hmap := P.presentation.fieldChangingPullback_fixedField_map T.presentation (relativeMap A h)
  change P.presentation.fieldChangingPullback T.presentation (F.map (localizationFunctor.map (relativeMap A h))) =
    ((sat A).presentation.atlas.restriction i j h).toBoundedRingHom at hmap
  exact (congrArg (fun f : BoundedRingHom T.presentation.topAlgebra P.presentation.topAlgebra =>
    f (eval T s)) hmap).symm.trans he

variable (d : IndexedAffinoidAtlas.FiniteChartGluingData (sat A).presentation.atlas)

/-- Restrict compatible test sections to the actual finite chart section algebra. -/
def finiteChartSections : AffinoidTestSections (ambient A) →+* d.SectionAlgebra where
  toFun s := ⟨fun k => eval (saturatedChartTest A (d.index k)) s, fun k l =>
    (eval_saturatedChartTest_restriction A (d.overlap_subset_left k l) s).trans
      (eval_saturatedChartTest_restriction A (d.overlap_subset_right k l) s).symm⟩
  map_one' := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

@[simp]
theorem projection_finiteChartSections (s : AffinoidTestSections (ambient A)) (k : Fin d.size) :
    d.projection k (finiteChartSections A d s) = eval (saturatedChartTest A (d.index k)) s := rfl

/-- The descended restriction to any chart in a Hausdorff union recovers
evaluation on that chart. -/
theorem originalRestriction_finiteChartSections [T2Space d.locus]
    (k : (sat A).presentation.atlas.Index)
    (hk : range ((sat A).presentation.atlas.chart k) ⊆ d.locus)
    (s : AffinoidTestSections (ambient A)) :
    d.originalRestriction k hk (finiteChartSections A d s) = eval (saturatedChartTest A k) s := by
  let a := (sat A).presentation.atlas
  let c := d.subordinateCoverOfHausdorff k hk
  apply c.domainCover.algebra_ext_of_restrict_eq
  intro t
  have he := d.original_comp_originalRestriction k hk (c.index t) (c.subset_parent t)
    (c.member t) (c.subset_member t)
  have hval := congrArg (fun f : BoundedAlgHom K d.SectionAlgebra (a.algebra (c.index t)) =>
    f (finiteChartSections A d s)) he
  change a.restriction (c.index t) k (c.subset_parent t)
      (d.originalRestriction k hk (finiteChartSections A d s)) =
    a.restriction (c.index t) (d.index (c.member t)) (c.subset_member t)
      (eval (saturatedChartTest A (d.index (c.member t))) s) at hval
  exact hval.trans
    ((eval_saturatedChartTest_restriction A (c.subset_member t) s).trans
      (eval_saturatedChartTest_restriction A (c.subset_parent t) s).symm)

/-- Evaluation in finite section algebras commutes with the canonical
restriction for contained Hausdorff chart unions. -/
theorem restrictionTo_finiteChartSections [T2Space d.locus]
    (e : IndexedAffinoidAtlas.FiniteChartGluingData (sat A).presentation.atlas)
    (hde : e.locus ⊆ d.locus) (s : AffinoidTestSections (ambient A)) :
    d.restrictionTo e hde (finiteChartSections A d s) = finiteChartSections A e s := by
  apply e.section_ext
  intro k
  have hproj := congrArg (fun f : BoundedAlgHom K d.SectionAlgebra
    ((sat A).presentation.atlas.algebra (e.index k)) => f (finiteChartSections A d s))
      (d.projection_comp_restrictionTo e hde k)
  exact hproj.trans
    (originalRestriction_finiteChartSections A d (e.index k) (fun _ hx =>
      hde (mem_iUnion.mpr ⟨k, hx⟩)) s)

end SpaceOverField.AffinoidTestSections

end Langlands.Analytic
