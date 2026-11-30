import Langlands.Geometry.Analytic.AffinoidTestSectionChartRestrictions
import Langlands.Geometry.Analytic.GroundFieldChangingChartSections

/-! # Evaluation of chart sections on affinoid tests -/

noncomputable section

open CategoryTheory Set

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Analytic

open CompleteUltrametricField SpaceOverField
open CompatibleAtlasPresentation (localizationFunctor saturationFunctor)
open PresentedAffinoidAlgebra.GroundFieldExtension (iota)

namespace TopChartPresentation

variable {K L : CompleteUltrametricField.{u}}
  (P : TopChartPresentation.{u, max u v, max u v} L)
  (T : TopChartPresentation.{u, max u v, max u v} K)

set_option maxHeartbeats 600000 in
/-- On greatest-chart objects the pullback of whole chart sections
recovers the actual bounded pullback on the greatest chart algebras. -/
theorem eval_chartSections_pullback (f : P.overField ⟶ T.overField)
    (s : T.presentation.atlas.ChartSections) :
    IndexedAffinoidAtlas.ChartSections.eval (a := P.presentation.atlas) P.topChart
        (ChartSections.pullback f s) =
      P.fieldChangingPullback T f
        (IndexedAffinoidAtlas.ChartSections.eval (a := T.presentation.atlas) T.topChart s) := by
  let e := fieldMap f
  let := e.normedAlgebra
  let E := T.extendTop e
  let r := P.fieldChangingRepresentative T f
  have hf : homMk (Y := P.overField) (X := T.overField) e (localizationFunctor.map r) = f :=
    (congrArg (homMk e) (P.localizationFunctor_map_fieldChangingRepresentative T f)).trans rfl
  have h := (ChartSections.pullback_homMk_localizationFunctor_map.{u, v} e
    (A := P.compatibleObject) (B := T.compatibleObject) r)
  rw [hf] at h
  let s' := extendChartSections.{u, v} e T.compatibleObject s
  let x := IndexedAffinoidAtlas.ChartSections.eval (a := T.presentation.atlas) T.topChart s
  let q := r.toStrongHom.pullbackAtTop E.topChart E.top_contains P.topChart
  have hval : IndexedAffinoidAtlas.ChartSections.eval (a := E.presentation.atlas) E.topChart s' =
      iota K L T.topAlgebra x :=
    eval_extendChartSections.{u, v} e T.compatibleObject T.topChart s
  have hp : ChartSections.pullback f s = CompatibleAtlasPresentation.chartSectionPullback r s' :=
    congrArg (fun k : T.presentation.atlas.ChartSections →+* P.presentation.atlas.ChartSections =>
      k s) h
  calc
    _ = IndexedAffinoidAtlas.ChartSections.eval (a := P.presentation.atlas) P.topChart
        (CompatibleAtlasPresentation.chartSectionPullback r s') := congrArg _ hp
    _ = q (IndexedAffinoidAtlas.ChartSections.eval (a := E.presentation.atlas) E.topChart s') :=
      CompatibleAtlasPresentation.eval_chartSectionPullback r s' P.topChart E.topChart
        (r.toStrongHom.image_chart_top E.topChart E.top_contains P.topChart)
    _ = q (iota K L T.topAlgebra x) := congrArg (fun y : E.topAlgebra => q y) hval
    _ = _ := rfl

end TopChartPresentation

namespace SpaceOverField.AffinoidTestSections

open SemilinearAffinoidProbe

variable {X Y : SpaceOverField.{u, v}}

/-- Pull a chart section back to an affinoid test and read it in
the full algebra of that test's greatest chart. -/
def evalChartSection (P : AffinoidTest X) :
    ChartSections X →+* P.presentation.topAlgebra :=
  (IndexedAffinoidAtlas.ChartSections.eval (a := P.presentation.presentation.atlas)
    P.presentation.topChart).toRingHom.comp (ChartSections.pullback P.map)

private theorem evalChartSection_comp (P Q : AffinoidTest X) (f : P.Hom Q) (s : ChartSections X) :
    P.presentation.fieldChangingPullback Q.presentation f.val (evalChartSection Q s) =
      evalChartSection P s := by
  have h := P.presentation.eval_chartSections_pullback Q.presentation f.val
    (ChartSections.pullback Q.map s)
  have hc := ChartSections.pullback_comp f.val Q.map
  rw [f.property] at hc
  exact h.symm.trans (congrArg
    (fun k : ChartSections X →+* ChartSections P.presentation.overField =>
      IndexedAffinoidAtlas.ChartSections.eval (a := P.presentation.presentation.atlas)
        P.presentation.topChart (k s)) hc.symm)

/-- Chart sections give compatible values on every affinoid test of the
space; the ground field of a test may differ from that of the space. -/
def ofChartSections : ChartSections X →+* AffinoidTestSections X where
  toFun s := ⟨fun P => evalChartSection P s, fun P Q f => evalChartSection_comp P Q f s⟩
  map_one' := Subtype.ext (funext fun P => map_one (evalChartSection P))
  map_zero' := Subtype.ext (funext fun P => map_zero (evalChartSection P))
  map_add' _ _ := Subtype.ext (funext fun P => map_add (evalChartSection P) _ _)
  map_mul' _ _ := Subtype.ext (funext fun P => map_mul (evalChartSection P) _ _)

@[simp]
theorem eval_ofChartSections (P : AffinoidTest X) (s : ChartSections X) :
    eval P (ofChartSections s) = evalChartSection P s := rfl

set_option maxHeartbeats 600000 in
/-- The evaluation on all tests respects pullback along every varying-field
analytic arrow. -/
theorem pullback_ofChartSections (f : X ⟶ Y) (s : ChartSections Y) :
    pullback f (ofChartSections s) = ofChartSections (ChartSections.pullback f s) := by
  apply Subtype.ext
  funext P
  let E := IndexedAffinoidAtlas.ChartSections.eval (a := P.presentation.presentation.atlas)
    P.presentation.topChart
  have h := congrArg (fun k : ChartSections Y →+* ChartSections P.presentation.overField => k s)
    (ChartSections.pullback_comp P.map f)
  change E (ChartSections.pullback (P.map ≫ f) s) =
    E (ChartSections.pullback P.map (ChartSections.pullback f s))
  exact congrArg E h

set_option maxHeartbeats 500000 in
/-- On the space of a greatest-chart presentation, the test section of the
chart section given by an element of the greatest-chart algebra is the test
section given by that element. -/
theorem ofChartSections_ofGreatestChart {K : CompleteUltrametricField.{u}}
    (P : TopChartPresentation.{u, max u v, max u v} K) (b : P.topAlgebra) :
    ofChartSections (X := P.overField)
        (IndexedAffinoidAtlas.ChartSections.ofGreatestChart P.topChart P.top_contains b) =
      ofTopAlgebra P b := by
  apply (topAlgebraEquiv P).injective
  let E := IndexedAffinoidAtlas.ChartSections.greatestChartEquiv
    (a := P.presentation.atlas) P.topChart P.top_contains
  change E (ChartSections.pullback (𝟙 P.overField) (E.symm b)) =
    topAlgebraEquiv P ((topAlgebraEquiv P).symm b)
  rw [ChartSections.pullback_id, RingHom.id_apply, E.apply_symm_apply,
    (topAlgebraEquiv P).apply_symm_apply]

variable {K : CompleteUltrametricField.{u}} (A : K.CompatibleCategory.{u, v})

private abbrev saturatedAtlas := (saturationFunctor.obj A).presentation.atlas
private abbrev ambient : SpaceOverField.{u, v} := withField K (localizationFunctor.obj A)

set_option maxHeartbeats 600000 in
/-- The value on the test of a saturated chart of the test section of a
chart section of the original atlas is the value on that chart of the
corresponding chart section of the saturated atlas. -/
theorem eval_saturatedChartTest_ofChartSections
    (i : (saturatedAtlas A).Index) (s : A.presentation.atlas.ChartSections) :
    eval (saturatedChartTest A i) (ofChartSections (X := ambient A) s) =
      IndexedAffinoidAtlas.ChartSections.eval (a := saturatedAtlas A) i
        ((IndexedAffinoidAtlas.ChartSections.saturationEquiv A.presentation.atlas).symm s) := by
  let P := saturatedChartTest A i
  let f := saturatedChartStrongInclusion A i
  let U := A.presentation.atlas.saturatedRepresentative i
  let F := fixedFieldAnalyticInclusion.{u, v} K
  have hm : P.map = F.map (localizationFunctor.map f) :=
    (congrArg F.map (localizationFunctor_map_saturatedChartStrongInclusion A i)).symm
  have h := ChartSections.pullback_fixedField_map.{u, v} (A := (saturatedChartProbe A i).atlas) f
  rw [← hm] at h
  let V := saturatedChartProbe A i
  let p := saturatedChartStrongInclusion_parent_admissible A i
  let E := IndexedAffinoidAtlas.ChartSections.eval (a := V.atlas.presentation.atlas) V.chart
  let x := IndexedAffinoidAtlas.ChartSections.eval (a := A.presentation.atlas) U.index s
  change E (ChartSections.pullback P.map s) = _
  calc
    _ = E (CompatibleAtlasPresentation.chartSectionPullback f s) :=
      congrArg (fun k : A.presentation.atlas.ChartSections →+* V.atlas.presentation.atlas.ChartSections =>
        E (k s)) h
    _ = f.pullback V.chart U.index p x :=
      CompatibleAtlasPresentation.eval_chartSectionPullback f s V.chart U.index p
    _ = U.domain.baseMap x :=
      congrArg (fun q : BoundedAlgHom K (A.presentation.atlas.algebra U.index) U.algebra => q x)
        (saturatedChartStrongInclusion_pullback_parent A i)
    _ = _ := (IndexedAffinoidAtlas.ChartSections.eval_saturationEquiv_symm
      A.presentation.atlas s i).symm

/-- Read a test section as a chart section of the original atlas: take its
values on the tests of all saturated charts and restrict to the original
charts. -/
def toChartSections : AffinoidTestSections (ambient A) →+* A.presentation.atlas.ChartSections :=
  (IndexedAffinoidAtlas.ChartSections.restrictSaturation A.presentation.atlas).toRingHom.comp
  { toFun := fun s => ⟨fun i => eval (saturatedChartTest A i) s,
      fun _ _ h => eval_saturatedChartTest_restriction A h s⟩
    map_one' := Subtype.ext rfl
    map_zero' := Subtype.ext rfl
    map_add' _ _ := Subtype.ext rfl
    map_mul' _ _ := Subtype.ext rfl }

/-- The original chart section is recovered by reading the corresponding
test values on the saturated atlas and restricting to the original charts. -/
theorem toChartSections_ofChartSections (s : A.presentation.atlas.ChartSections) :
    toChartSections A (ofChartSections (X := ambient A) s) = s := by
  let e := IndexedAffinoidAtlas.ChartSections.saturationEquiv A.presentation.atlas
  let t : (saturatedAtlas A).ChartSections := ⟨fun i =>
      eval (saturatedChartTest A i) (ofChartSections (X := ambient A) s),
    fun _ _ h => eval_saturatedChartTest_restriction A h _⟩
  have h : t = e.symm s := IndexedAffinoidAtlas.ChartSections.ext fun i =>
    eval_saturatedChartTest_ofChartSections A i s
  change e t = s
  exact (congrArg e h).trans (e.apply_symm_apply s)

end SpaceOverField.AffinoidTestSections
end Langlands.Analytic
