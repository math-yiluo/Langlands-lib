import Langlands.Geometry.Analytic.SemilinearAffinoidProbeComparison

/-! # Bounded pullback between greatest-chart spaces with varying fields -/

noncomputable section

open CategoryTheory Set

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Analytic.TopChartPresentation

open CompleteUltrametricField
open CompatibleAtlasPresentation (localizationFunctor localizedSpaceFunctor_map)
open SpaceOverField
open AffinoidAtlasPresentation
open AffinoidAtlasPresentation.GroundFieldExtension.CompleteField
  (compatibleExtend compatibleExtendId compatibleExtendComp)
open IndexedAffinoidAtlas.GroundFieldExtension
  (range_chart_subset_iff projection_chart towerCompatibleInv_pullback_same unitCompatibleMap_pullback_same)
open PresentedAffinoidAlgebra.GroundFieldExtension (iota map_iota towerEquiv_iota unitEquiv_apply)

variable {K L M : CompleteUltrametricField.{u}}

/-- The compatible indexing of the given greatest-chart presentation. -/
abbrev compatibleObject (P : TopChartPresentation.{u, max u v, max u v} K) :
    K.CompatibleCategory.{u, v} :=
  ⟨P.presentation⟩

/-- The associated object of the category with varying fields. -/
abbrev overField (P : TopChartPresentation.{u, max u v, max u v} K) : SpaceOverField.{u, v} :=
  withField K (localizationFunctor.obj P.compatibleObject)

/-- The full algebra on the greatest chart. -/
abbrev topAlgebra (P : TopChartPresentation.{u, max u v, max u v} K) :=
  P.presentation.atlas.algebra P.topChart

/-- Scalar extension retains the greatest chart and every containment in it. -/
def extendTop (P : TopChartPresentation.{u, max u v, max u v} K) (e : K ⟶ L) :
    TopChartPresentation.{u, max u v, max u v} L where
  presentation := ((compatibleExtend e).obj P.compatibleObject).presentation
  topChart := P.topChart
  top_contains i := by
    let := e.normedAlgebra
    exact (range_chart_subset_iff K L P.presentation.atlas i P.topChart).2 (P.top_contains i)

variable (P : TopChartPresentation.{u, max u v, max u v} M)
  (Q : TopChartPresentation.{u, max u v, max u v} L)
  (R : TopChartPresentation.{u, max u v, max u v} K)

/-- A varying-field analytic arrow between greatest-chart objects lifts
to a compatible strong map into the scalar-extended target. -/
def fieldChangingRepresentative (f : P.overField ⟶ Q.overField) :
    P.compatibleObject ⟶ (Q.extendTop (fieldMap f)).compatibleObject :=
  (greatestTargetHomEquiv (Q.extendTop (fieldMap f)).topChart
    (Q.extendTop (fieldMap f)).top_contains).symm (analyticMap f)

@[simp]
theorem localizationFunctor_map_fieldChangingRepresentative (f : P.overField ⟶ Q.overField) :
    localizationFunctor.map (P.fieldChangingRepresentative Q f) = analyticMap f := by
  let T := Q.extendTop (fieldMap f)
  rw [← greatestTargetHomEquiv_apply T.topChart T.top_contains,
    fieldChangingRepresentative, Equiv.apply_symm_apply]

/-- Pullback of full sections along the actual varying-field arrow. -/
def fieldChangingPullback (f : P.overField ⟶ Q.overField) :
    BoundedRingHom Q.topAlgebra P.topAlgebra :=
  let e := fieldMap f
  letI := e.normedAlgebra
  let T := Q.extendTop e
  ((P.fieldChangingRepresentative Q f).toStrongHom.pullbackAtTop T.topChart
    T.top_contains P.topChart).toBoundedRingHom.comp
      (iota L M Q.topAlgebra).toBoundedRingHom

/-- The pullback gives the actual spectrum map between the two greatest
charts, including the projection from the scalar-extended target. -/
theorem fieldChangingPullback_chart (f : P.overField ⟶ Q.overField) (x : BanachSpectrum P.topAlgebra) :
    Q.presentation.atlas.chart Q.topChart (BanachSpectrum.comap (P.fieldChangingPullback Q f) x) =
      underlyingMap f (P.presentation.atlas.chart P.topChart x) := by
  let e := fieldMap f
  let := e.normedAlgebra
  let T := Q.extendTop e
  let r := P.fieldChangingRepresentative Q f
  let q := r.toStrongHom.pullbackAtTop T.topChart T.top_contains P.topChart
  let y : BanachSpectrum T.topAlgebra := BanachSpectrum.comap q.toBoundedRingHom x
  have hchart := r.toStrongHom.chart_comm P.topChart T.topChart
    (r.toStrongHom.image_chart_top T.topChart T.top_contains P.topChart) x
  change T.presentation.atlas.chart T.topChart y = r.baseMap (P.presentation.atlas.chart P.topChart x)
    at hchart
  calc
    _ = (localizedExtendProjection e).app (localizationFunctor.obj Q.compatibleObject)
        (T.presentation.atlas.chart T.topChart y) :=
      (projection_chart L M Q.presentation.atlas Q.topChart y).symm
    _ = (localizedExtendProjection e).app (localizationFunctor.obj Q.compatibleObject)
        (M.underlyingSpace.map (localizationFunctor.map r) (P.presentation.atlas.chart P.topChart x)) := by
      rw [localizedSpaceFunctor_map]
      exact congrArg _ hchart
    _ = _ := by rw [localizationFunctor_map_fieldChangingRepresentative]; rfl

private theorem pullbackAtTop_left_inverse
    (T : TopChartPresentation.{u, max u v, max u v} M)
    (r : P.compatibleObject ⟶ T.compatibleObject) (t : T.compatibleObject ⟶ P.compatibleObject)
    (h : r ≫ t = 𝟙 P.compatibleObject) (s : P.topAlgebra) :
    r.toStrongHom.pullbackAtTop T.topChart T.top_contains P.topChart
      (t.toStrongHom.pullbackAtTop P.topChart P.top_contains T.topChart s) = s := by
  have hrT := r.toStrongHom.image_chart_top T.topChart T.top_contains P.topChart
  have htP := t.toStrongHom.image_chart_top P.topChart P.top_contains T.topChart
  have hrt := (r ≫ t).toStrongHom.image_chart_top P.topChart P.top_contains P.topChart
  have hcomp := CompatibleStrongHom.comp_pullback r t P.topChart T.topChart P.topChart hrT htP hrt
  change (r ≫ t).toStrongHom.pullbackAtTop P.topChart P.top_contains P.topChart = _ at hcomp
  calc
    _ = (r ≫ t).toStrongHom.pullbackAtTop P.topChart P.top_contains P.topChart s :=
      congrArg (fun φ : BoundedAlgHom M P.topAlgebra P.topAlgebra => φ s) hcomp.symm
    _ = P.presentation.atlas.restriction P.topChart P.topChart subset_rfl s :=
      congrArg (fun f : P.compatibleObject ⟶ P.compatibleObject =>
        f.toStrongHom.pullbackAtTop P.topChart P.top_contains P.topChart s) h
    _ = s := congrArg (fun φ : BoundedAlgHom M P.topAlgebra P.topAlgebra => φ s)
      (P.presentation.atlas.restriction_id P.topChart _)

set_option maxHeartbeats 500000 in
/-- The scalar unit comparison yields the identity on the full algebra. -/
theorem fieldChangingPullback_id :
    P.fieldChangingPullback P (𝟙 P.overField) = BoundedRingHom.id P.topAlgebra := by
  let e : M ⟶ M := 𝟙 M
  let := e.normedAlgebra
  let T := P.extendTop e
  let t := (compatibleExtendId M).app P.compatibleObject
  let r := P.fieldChangingRepresentative P (𝟙 P.overField)
  have hr : localizationFunctor.map r = (localizedExtendId M).inv.app
      (localizationFunctor.obj P.compatibleObject) :=
    P.localizationFunctor_map_fieldChangingRepresentative P (𝟙 P.overField)
  have hrcomp : r ≫ t = 𝟙 P.compatibleObject := by
    apply (greatestTargetHomEquiv P.topChart P.top_contains).injective
    simp only [greatestTargetHomEquiv_apply, Functor.map_comp]
    rw [hr, ← localizedExtendId_hom_app]
    exact ((localizedExtendId M).inv_hom_id_app (localizationFunctor.obj P.compatibleObject)).trans
      (CategoryTheory.Functor.map_id localizationFunctor P.compatibleObject).symm
  let htP := t.toStrongHom.image_chart_top P.topChart P.top_contains T.topChart
  let p := r.toStrongHom.pullbackAtTop T.topChart T.top_contains P.topChart
  let q := t.pullback T.topChart P.topChart htP
  have hq (s : P.topAlgebra) : q s = iota M M P.topAlgebra s := by
    have he := unitCompatibleMap_pullback_same M P.presentation P.topChart htP
    change q = (PresentedAffinoidAlgebra.GroundFieldExtension.unitEquiv M P.topAlgebra).toBoundedAlgHom
      at he
    rw [he]
    exact unitEquiv_apply _ _ _
  apply BoundedRingHom.ext
  intro s
  change p (iota M M P.topAlgebra s) = s
  exact (congrArg (fun y : T.topAlgebra => p y) (hq s).symm).trans
    (pullbackAtTop_left_inverse P T r t hrcomp s)

private theorem fieldChangingRepresentative_comp
    (f : P.overField ⟶ Q.overField) (g : Q.overField ⟶ R.overField) :
    P.fieldChangingRepresentative R (f ≫ g) =
      P.fieldChangingRepresentative Q f ≫
        (compatibleExtend (fieldMap f)).map (Q.fieldChangingRepresentative R g) ≫
        (compatibleExtendComp (fieldMap g) (fieldMap f)).inv.app R.compatibleObject := by
  let a := fieldMap g
  let b := fieldMap f
  let T := R.extendTop (fieldMap (f ≫ g))
  let μ := (compatibleExtendComp a b).app R.compatibleObject
  let ν := (localizedExtendComp a b).app (localizationFunctor.obj R.compatibleObject)
  have hμ : localizationFunctor.mapIso μ = ν :=
    Iso.ext (localizedExtendComp_hom_app a b R.compatibleObject).symm
  have hi : localizationFunctor.map μ.inv = ν.inv := congrArg Iso.inv hμ
  apply (greatestTargetHomEquiv (B := T.compatibleObject) T.topChart T.top_contains).injective
  simp only [greatestTargetHomEquiv_apply, Functor.map_comp,
    localizationFunctor_map_fieldChangingRepresentative]
  rw [← localizedExtend_map, localizationFunctor_map_fieldChangingRepresentative]
  change analyticMap (f ≫ g) = analyticMap f ≫
    (localizedExtend b).map (analyticMap g) ≫ localizationFunctor.map μ.inv
  rw [hi]
  rfl

/-- The composite pullback is composition of the full bounded ring maps,
with the tower comparison accounting for the two scalar legs. -/
theorem fieldChangingPullback_comp
    (f : P.overField ⟶ Q.overField) (g : Q.overField ⟶ R.overField) :
    P.fieldChangingPullback R (f ≫ g) =
      (P.fieldChangingPullback Q f).comp (Q.fieldChangingPullback R g) := by
  let a := fieldMap g
  let b := fieldMap f
  let := a.normedAlgebra
  let := b.normedAlgebra
  let := (a ≫ b).normedAlgebra
  let : IsScalarTower K L M := a.isScalarTower_comp b
  let Q' := Q.extendTop b
  let R' := R.extendTop a
  let R'' := R'.extendTop b
  let T := R.extendTop (a ≫ b)
  let α := P.fieldChangingRepresentative Q f
  let β := Q.fieldChangingRepresentative R g
  let β' := (compatibleExtend b).map β
  let δ := (compatibleExtendComp a b).inv.app R.compatibleObject
  let p := α.toStrongHom.pullbackAtTop Q'.topChart Q'.top_contains P.topChart
  let q := β.toStrongHom.pullbackAtTop R'.topChart R'.top_contains Q.topChart
  let q' := β'.toStrongHom.pullbackAtTop R''.topChart R''.top_contains Q'.topChart
  let d := δ.toStrongHom.pullbackAtTop T.topChart T.top_contains R''.topChart
  have hα := α.toStrongHom.image_chart_top Q'.topChart Q'.top_contains P.topChart
  have hβ := β'.toStrongHom.image_chart_top R''.topChart R''.top_contains Q'.topChart
  have hδ := δ.toStrongHom.image_chart_top T.topChart T.top_contains R''.topChart
  have hβδ := β'.toStrongHom.comp_admissible δ.toStrongHom Q'.topChart R''.topChart
    T.topChart hβ hδ
  have hγ := (α ≫ β' ≫ δ).toStrongHom.image_chart_top T.topChart T.top_contains P.topChart
  have h := (CompatibleStrongHom.comp_pullback α (β' ≫ δ) P.topChart Q'.topChart
    T.topChart hα hβδ hγ).trans
    (congrArg p.comp (CompatibleStrongHom.comp_pullback β' δ Q'.topChart R''.topChart
      T.topChart hβ hδ hβδ))
  have hcomp : ((α ≫ β' ≫ δ) : P.compatibleObject ⟶ T.compatibleObject).toStrongHom.pullbackAtTop
      T.topChart T.top_contains P.topChart = p.comp (q'.comp d) := h
  apply BoundedRingHom.ext
  intro s
  change (P.fieldChangingRepresentative R (f ≫ g)).toStrongHom.pullbackAtTop
    T.topChart T.top_contains P.topChart (iota K M R.topAlgebra s) =
      p (iota L M Q.topAlgebra (q (iota K L R.topAlgebra s)))
  rw [fieldChangingRepresentative_comp, hcomp]
  change p (q' (d (iota K M R.topAlgebra s))) = _
  have hd : d (iota K M R.topAlgebra s) =
      iota L M R'.topAlgebra (iota K L R.topAlgebra s) := by
    have hd' := towerCompatibleInv_pullback_same K L M R.presentation.atlas R.topChart hδ
    change d = _ at hd'
    rw [hd', ← towerEquiv_iota K L M R.topAlgebra]
    exact BoundedAlgEquiv.symm_apply_apply _ _
  rw [hd]
  change p (PresentedAffinoidAlgebra.GroundFieldExtension.map L M q
    (iota L M R'.topAlgebra (iota K L R.topAlgebra s))) = _
  rw [map_iota]

/-- A spectral bound transports through a conjugating isomorphism of
greatest-chart spaces, even when the isomorphism changes fields. -/
theorem spectralBound_of_fieldChangingIso
    (e : P.overField ≅ Q.overField)
    (a : P.overField ⟶ P.overField) (b : Q.overField ⟶ Q.overField)
    (h : a ≫ e.hom = e.hom ≫ b) (s : P.topAlgebra) {ε : ℝ}
    (hbound : let t := Q.fieldChangingPullback P e.inv s
      ∀ y : BanachSpectrum Q.topAlgebra, y (Q.fieldChangingPullback Q b t - t) ≤ ε) :
    ∀ x : BanachSpectrum P.topAlgebra, x (P.fieldChangingPullback P a s - s) ≤ ε := by
  let r := P.fieldChangingPullback Q e.hom
  let t := Q.fieldChangingPullback P e.inv s
  have ht : r t = s := by
    have heq := (fieldChangingPullback_comp P Q P e.hom e.inv).symm.trans
      ((congrArg (P.fieldChangingPullback P) e.hom_inv_id).trans (P.fieldChangingPullback_id))
    exact congrArg (fun m : BoundedRingHom P.topAlgebra P.topAlgebra => m s) heq
  have hcomm := (fieldChangingPullback_comp P P Q a e.hom).symm.trans
    ((congrArg (P.fieldChangingPullback Q) h).trans (fieldChangingPullback_comp P Q Q e.hom b))
  have hb : P.fieldChangingPullback P a (r t) = r (Q.fieldChangingPullback Q b t) :=
    congrArg (fun m : BoundedRingHom Q.topAlgebra P.topAlgebra => m t) hcomm
  intro x
  rw [← ht, hb]
  rw [← map_sub r.toRingHom]
  exact hbound (BanachSpectrum.comap r x)

end Langlands.Analytic.TopChartPresentation

namespace Langlands.Analytic.SpaceOverField.SemilinearAffinoidProbe

open CompleteUltrametricField
open CompatibleAtlasPresentation (localizationFunctor)

variable {X : SpaceOverField.{u, v}} (U : SemilinearAffinoidProbe X)

/-- The given greatest chart of the affinoid probe. -/
abbrev topPresentation : TopChartPresentation.{u, max u v, max u v} X.field :=
  ⟨U.atlas.presentation, U.chart, U.contains⟩

theorem fieldChangingPullback_eq_boundedPullback
    (a : withField X.field (localizationFunctor.obj U.atlas) ⟶
      withField X.field (localizationFunctor.obj U.atlas)) :
    U.topPresentation.fieldChangingPullback U.topPresentation a = U.boundedPullback a := rfl

end Langlands.Analytic.SpaceOverField.SemilinearAffinoidProbe
