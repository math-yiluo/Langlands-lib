import Langlands.Geometry.Analytic.AffinoidTestChartFactorization
import Langlands.Geometry.Analytic.AffinoidTestSectionComparison
import Langlands.Geometry.Analytic.CompatibleLocalizedFractions

/-! # Equivalence of chart sections and compatible affinoid test sections

For a compatible presentation `A` over a complete ultrametric field `K`,
`chartSectionEquiv A` is a ring isomorphism from the chart sections of the
atlas of `A` to the affinoid test sections of `withField K (Q.obj A)`, where
`Q` is the localization functor. Its maps are `ofChartSections` and
`toChartSections A`. The tests include arrows that change the ground field.
-/

noncomputable section

open CategoryTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Analytic.SpaceOverField.AffinoidTestSections

open CompleteUltrametricField
open CompatibleAtlasPresentation (localizationFunctor saturationFunctor rightFractionRepresentative)
open AffinoidAtlasPresentation.GroundFieldExtension.CompleteField (compatibleExtend)

private theorem testPullback_eq_ofChartSections
    {X : SpaceOverField.{u, v}} (P : AffinoidTest X) (s : AffinoidTestSections X) :
    pullback P.map s = ofChartSections (X := P.presentation.overField)
      (IndexedAffinoidAtlas.ChartSections.ofGreatestChart
        P.presentation.topChart P.presentation.top_contains (eval P s)) := by
  rw [ofChartSections_ofGreatestChart]
  apply (topAlgebraEquiv P.presentation).injective
  calc
    topAlgebraEquiv P.presentation (pullback P.map s) =
        eval ⟨P.groundField, P.presentation, 𝟙 _⟩ (pullback P.map s) := rfl
    _ = eval P s := by rw [eval_pullback, Category.id_comp]
    _ = _ := ((topAlgebraEquiv P.presentation).apply_symm_apply (eval P s)).symm

private theorem chartPullback_injective_of_iso
    {X Y : SpaceOverField.{u, v}} (b : X ≅ Y) :
    Function.Injective (ChartSections.pullback b.hom) := by
  have h : (ChartSections.pullback b.inv).comp (ChartSections.pullback b.hom) =
      RingHom.id (ChartSections Y) := by
    rw [← ChartSections.pullback_comp, Iso.inv_hom_id, ChartSections.pullback_id]
  have he (s : ChartSections Y) :
      ChartSections.pullback b.inv (ChartSections.pullback b.hom s) = s :=
    congrArg (fun k : ChartSections Y →+* ChartSections Y => k s) h
  intro s t hst
  exact (he s).symm.trans ((congrArg (ChartSections.pullback b.inv) hst).trans (he t))

variable {K : CompleteUltrametricField.{u}} (A : K.CompatibleCategory.{u, v})

private abbrev sat (B : K.CompatibleCategory.{u, v}) :
    SaturatedAtlasPresentation.{u, max u v, max u v} K :=
  saturationFunctor.obj B

private abbrev ambient (B : K.CompatibleCategory.{u, v}) : SpaceOverField.{u, v} :=
  withField K (localizationFunctor.obj B)

set_option maxHeartbeats 1600000 in
/-- Two affinoid test sections of `withField K (Q.obj A)` are equal when they
have the same values on the tests `saturatedChartTest A (originalSaturatedIndex j)`
of all original charts `j` of `A`. -/
theorem ext_of_originalChartTests {s t : AffinoidTestSections (ambient A)}
    (h : ∀ j : A.presentation.atlas.Index,
      eval (saturatedChartTest A (A.presentation.atlas.originalSaturatedIndex j)) s =
        eval (saturatedChartTest A (A.presentation.atlas.originalSaturatedIndex j)) t) : s = t := by
  apply Subtype.ext
  funext P
  let L := P.groundField
  let e := fieldMap P.map
  let F := fixedFieldAnalyticInclusion.{u, v} L
  let r := rightFractionRepresentative (A := P.presentation.compatibleObject)
    (B := (compatibleExtend.{u, v} e).obj A) (analyticMap P.map)
  let B : L.CompatibleCategory.{u, v} := r.val.X'
  let d : ambient B ≅ P.presentation.overField :=
    F.mapIso (CompatibleAtlasPresentation.localizedQuasiIso r.val.s r.val.hs)
  let f : ambient B ⟶ ambient A := homMk e (localizationFunctor.map r.val.f)
  have hf : d.hom ≫ P.map = f :=
    (fixedField_comp_homMk.{u, v} e (B := localizationFunctor.obj A)
      (localizationFunctor.map r.val.s) (analyticMap P.map)).trans
      (congrArg (homMk (X := ambient A) (Y := ambient B) e) r.property)
  let E := IndexedAffinoidAtlas.ChartSections.greatestChartEquiv
    (a := P.presentation.presentation.atlas) P.presentation.topChart P.presentation.top_contains
  have value (w : AffinoidTestSections (ambient A)) :
      pullback f w = ofChartSections (X := ambient B)
        (ChartSections.pullback d.hom (E.symm (eval P w))) := by
    let x : ChartSections P.presentation.overField := E.symm (eval P w)
    calc
      pullback f w = pullback (d.hom ≫ P.map) w :=
        congrArg (fun k : ambient B ⟶ ambient A => pullback k w) hf.symm
      _ = pullback d.hom (pullback P.map w) :=
        congrArg (fun k : AffinoidTestSections (ambient A) →+* AffinoidTestSections (ambient B) =>
          k w) (pullback_comp d.hom P.map)
      _ = pullback d.hom (ofChartSections x) :=
        congrArg (pullback d.hom) (testPullback_eq_ofChartSections P w)
      _ = _ := pullback_ofChartSections d.hom x
  have hv :
      ChartSections.pullback d.hom (E.symm (eval P s)) =
        ChartSections.pullback d.hom (E.symm (eval P t)) := by
    apply (IndexedAffinoidAtlas.ChartSections.saturationEquiv B.presentation.atlas).symm.injective
    apply IndexedAffinoidAtlas.ChartSections.ext
    intro i
    let p : AffinoidTest (ambient A) := ⟨L, (saturatedChartTest B i).presentation,
      (saturatedChartTest B i).map ≫ f⟩
    let b := factorChartTestThroughOriginal A e r.val.f i
    let q := saturatedChartTest A (A.presentation.atlas.originalSaturatedIndex b.1)
    let g : p.Hom q := b.2
    have hv (w : AffinoidTestSections (ambient A)) :
        IndexedAffinoidAtlas.ChartSections.eval (a := (sat B).presentation.atlas) i
            ((IndexedAffinoidAtlas.ChartSections.saturationEquiv B.presentation.atlas).symm
              (ChartSections.pullback d.hom (E.symm (eval P w)))) =
          eval p w :=
      (eval_saturatedChartTest_ofChartSections B i _).symm.trans
        ((congrArg (eval (saturatedChartTest B i)) (value w).symm).trans
          (eval_pullback w (saturatedChartTest B i) f))
    exact (hv s).trans ((eval_comp p q g s).symm.trans
      ((congrArg (p.presentation.fieldChangingPullback q.presentation g.val) (h b.1)).trans
        ((eval_comp p q g t).trans (hv t).symm)))
  exact E.symm.injective (chartPullback_injective_of_iso d hv)

/-- The component at a saturated index `i` of the saturated chart section
determined by `toChartSections A s` is the value of `s` on
`saturatedChartTest A i`. -/
theorem eval_saturatedChartTest_toChartSections
    (i : (sat A).presentation.atlas.Index) (s : AffinoidTestSections (ambient A)) :
    IndexedAffinoidAtlas.ChartSections.eval (a := (sat A).presentation.atlas) i
        ((IndexedAffinoidAtlas.ChartSections.saturationEquiv A.presentation.atlas).symm
          (toChartSections A s)) =
      eval (saturatedChartTest A i) s := by
  let w : (sat A).presentation.atlas.ChartSections :=
    ⟨fun i => eval (saturatedChartTest A i) s,
      fun _ _ h => eval_saturatedChartTest_restriction A h s⟩
  let E := IndexedAffinoidAtlas.ChartSections.saturationEquiv A.presentation.atlas
  change IndexedAffinoidAtlas.ChartSections.eval (a := (sat A).presentation.atlas) i (E.symm (E w)) = _
  rw [E.symm_apply_apply]
  rfl

set_option maxHeartbeats 750000 in
/-- `ofChartSections` is a left inverse of `toChartSections A`. -/
theorem ofChartSections_toChartSections (s : AffinoidTestSections (ambient A)) :
    ofChartSections (X := ambient A) (toChartSections A s) = s := by
  apply ext_of_originalChartTests A
  intro j
  let i : (sat A).presentation.atlas.Index := A.presentation.atlas.originalSaturatedIndex j
  exact (eval_saturatedChartTest_ofChartSections A i (toChartSections A s)).trans
    (eval_saturatedChartTest_toChartSections A i s)

set_option maxHeartbeats 600000 in
/-- The ring isomorphism between the chart sections of the atlas of `A` and
the affinoid test sections of `withField K (Q.obj A)`, with forward map
`ofChartSections` and inverse `toChartSections A`. -/
def chartSectionEquiv :
    A.presentation.atlas.ChartSections ≃+* AffinoidTestSections (ambient A) := by
  let f : A.presentation.atlas.ChartSections →+* AffinoidTestSections (ambient A) :=
    ofChartSections (X := ambient A)
  exact { f with
    invFun := toChartSections A
    left_inv := toChartSections_ofChartSections A
    right_inv := ofChartSections_toChartSections A }

end Langlands.Analytic.SpaceOverField.AffinoidTestSections
