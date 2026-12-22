import Langlands.Stabilization.Elliptic.SL2.TorusCentralizer
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Global.AdelicHaarUnimodularityProof
import Langlands.GroupScheme.Reductive.SpecialLinear

/-! # Centralizer measures transported from the adelic norm-one tori -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.SL2

open Global TraceFormula BaseChange Endoscopy.EllipticSL2 MeasureTheory MeasureTheory.Measure
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped CategoryTheory.MonObj MatrixGroups

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

section Invariance

/-- A left-invariant measure on a commutative group is right invariant. -/
theorem isMulRightInvariant_of_commute {C : Type*} [Group C] [MeasurableSpace C]
    (ν : Measure C) [ν.IsMulLeftInvariant] (hc : ∀ a b : C, a * b = b * a) :
    ν.IsMulRightInvariant :=
  ⟨fun g => by
    have h : (fun a : C => a * g) = (fun a => g * a) := funext fun a => hc a g
    rw [h]
    exact map_mul_left_eq_self ν g⟩

variable {T C : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
  [MeasurableSpace T] [BorelSpace T] [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
  [MeasurableSpace C] [BorelSpace C]

/-- The image of a regular Haar measure of a commutative group is a regular two-sided
Haar measure. -/
theorem map_haar_regular_rightInvariant (m : Measure T) [m.IsHaarMeasure] [m.Regular]
    (e : T ≃ₜ* C) (hT : ∀ v w : T, v * w = w * v) :
    (m.map e).IsHaarMeasure ∧ (m.map e).Regular ∧ (m.map e).IsMulRightInvariant := by
  refine ⟨inferInstance, Regular.map e.toHomeomorph, ?_⟩
  apply isMulRightInvariant_of_commute
  intro a b
  apply e.symm.injective
  rw [map_mul, map_mul, hT]

end Invariance

section Transport

variable {F : Type} [Field F] [NumberField F]

private local instance : _root_.AlgebraicGeometry.IsAffine (group F).X.left :=
  GroupScheme.SpecialLinear.isAffine_groupScheme (Fin 2) (CommRingCat.of F)

/-- A norm-one point over `F`, viewed over the adeles. -/
abbrev adelicTorusPoint {d : F} (z : Torus d) : Torus (algebraMap F (Adeles F) d) :=
  mapTorus (diagonal F) d z

theorem map_embed_eq {d : F} (z : Torus d) :
    Matrix.SpecialLinearGroup.map (diagonal F) (embed d z) =
      embed (algebraMap F (Adeles F) d) (adelicTorusPoint z) :=
  (embed_map (diagonal F) z).symm

theorem isUnit_adelicTorusPoint_im {d : F} {z : Torus d} (hz : z.val.val.im ≠ 0) :
    IsUnit (adelicTorusPoint z).val.val.im :=
  (isUnit_iff_ne_zero.mpr hz).map (diagonal F)

theorem adelicTorusPoint_inv {d : F} (z : Torus d) :
    adelicTorusPoint z⁻¹ = (adelicTorusPoint z)⁻¹ :=
  map_inv (mapTorus (diagonal F) d) z

variable {d : F} [IsAffine (schemeTorus d).toGrp.X.left]
  [LocallyOfFiniteType (schemeTorus d).toGrp.X.hom] [LocallyOfFiniteType (group F).X.hom]
  {x : AdelicGroupPoints F (group F)}

/-- The two directions of the identification depend only on the conjugation map. -/
theorem map_centralizerEquiv_congr (m : Measure (AdelicGroupPoints F (schemeTorus d).toGrp))
    {zA zA' : Torus (algebraMap F (Adeles F) d)} (hb : IsUnit zA.val.val.im)
    (hb' : IsUnit zA'.val.val.im) {g g' : GL (Fin 2) (Adeles F)}
    (hg : conjSL g (embed _ zA) = coordinates F (Adeles F) x)
    (hg' : conjSL g' (embed _ zA') = coordinates F (Adeles F) x)
    (h : centralizerHom (d := d) g = centralizerHom g') :
    m.map (centralizerEquiv hb hg) = m.map (centralizerEquiv hb' hg') := by
  have hcoe : ⇑(centralizerEquiv hb hg) = ⇑(centralizerEquiv hb' hg') :=
    funext fun w => Subtype.ext (by
      rw [centralizerEquiv_apply, centralizerEquiv_apply, h])
  rw [hcoe]

/-- Transporters of the same point give the same measure. -/
theorem map_centralizerEquiv_eq (m : Measure (AdelicGroupPoints F (schemeTorus d).toGrp))
    {zA : Torus (algebraMap F (Adeles F) d)} (hb : IsUnit zA.val.val.im)
    {g g' : GL (Fin 2) (Adeles F)}
    (hg : conjSL g (embed _ zA) = coordinates F (Adeles F) x)
    (hg' : conjSL g' (embed _ zA) = coordinates F (Adeles F) x) :
    m.map (centralizerEquiv hb hg) = m.map (centralizerEquiv hb hg') :=
  map_centralizerEquiv_congr m hb hb hg hg' (centralizerHom_eq_of_conjSL_eq hb hg hg')

/-- The inverse point gives the same measure, by inversion invariance of Haar
measure on the commutative adelic torus. -/
theorem map_centralizerEquiv_inv (m : Measure (AdelicGroupPoints F (schemeTorus d).toGrp))
    [m.IsHaarMeasure] {zA zA' : Torus (algebraMap F (Adeles F) d)}
    (hb : IsUnit zA.val.val.im) (hb' : IsUnit zA'.val.val.im) (hinv : zA' = zA⁻¹)
    {g g' : GL (Fin 2) (Adeles F)}
    (hg : conjSL g (embed _ zA) = coordinates F (Adeles F) x)
    (hg' : conjSL g' (embed _ zA') = coordinates F (Adeles F) x) :
    m.map (centralizerEquiv hb' hg') = m.map (centralizerEquiv hb hg) := by
  subst hinv
  have h1 : centralizerHom (d := d) (g' * reflection) = centralizerHom g :=
    centralizerHom_eq_of_conjSL_eq hb (conjSL_mul_reflection hg') hg
  have hcoe : ⇑(centralizerEquiv hb' hg') = ⇑(centralizerEquiv hb hg) ∘ Inv.inv :=
    funext fun w => Subtype.ext (by
      change centralizerHom g' w = centralizerHom g w⁻¹
      rw [← h1, centralizerHom_mul_reflection, inv_inv])
  let := torusCommGroup d
  have hm : m.map Inv.inv = m := map_inv_eq_self m
  rw [hcoe, ← Measure.map_map (g := ⇑(centralizerEquiv hb hg))
    (centralizerEquiv hb hg).continuous.measurable measurable_inv, hm]

omit [IsAffine (schemeTorus d).toGrp.X.left] [LocallyOfFiniteType (schemeTorus d).toGrp.X.hom]
  [LocallyOfFiniteType (group F).X.hom] in
/-- Conjugating the point conjugates the transporter. -/
theorem conjSL_twistedConj {zA : Torus (algebraMap F (Adeles F) d)}
    {g : GL (Fin 2) (Adeles F)} (hg : conjSL g (embed _ zA) = coordinates F (Adeles F) x)
    (y : AdelicGroupPoints F (group F)) :
    conjSL (Matrix.SpecialLinearGroup.toGL (coordinates F (Adeles F) y)⁻¹ * g) (embed _ zA) =
      coordinates F (Adeles F) (twistedConj (MonoidHom.id _) y x) := by
  rw [conjSL_mul_apply, hg, conjSL_toGL, inv_inv, twistedConj, MonoidHom.id_apply, map_mul,
    map_mul, map_inv]

omit [IsAffine (schemeTorus d).toGrp.X.left] [LocallyOfFiniteType (schemeTorus d).toGrp.X.hom]
  [LocallyOfFiniteType (group F).X.hom] in
theorem centralizerHom_conj (g : GL (Fin 2) (Adeles F)) (y : AdelicGroupPoints F (group F))
    (w : AdelicGroupPoints F (schemeTorus d).toGrp) :
    centralizerHom (Matrix.SpecialLinearGroup.toGL (coordinates F (Adeles F) y)⁻¹ * g) w =
      y⁻¹ * centralizerHom g w * y := by
  apply (coordinates F (Adeles F)).injective
  rw [coordinates_centralizerHom, conjSL_mul_apply, conjSL_toGL, inv_inv,
    ← coordinates_centralizerHom, map_mul, map_mul, map_inv]

omit [IsAffine (schemeTorus d).toGrp.X.left] [LocallyOfFiniteType (schemeTorus d).toGrp.X.hom]

/-- The measure of a volume on the torus, carried to the centralizer of `x` by a
transporter. -/
def transportedMeasure (V : AdelicVolume F (schemeTorus d).toGrp)
    {zA : Torus (algebraMap F (Adeles F) d)} (hb : IsUnit zA.val.val.im)
    {g : GL (Fin 2) (Adeles F)} (hg : conjSL g (embed _ zA) = coordinates F (Adeles F) x) :
    Measure (twistedCentralizer (MonoidHom.id (AdelicGroupPoints F (group F))) x) :=
  letI := V.affine
  letI := V.finiteType
  V.full.map (centralizerEquiv hb hg)

theorem transportedMeasure_properties (V : AdelicVolume F (schemeTorus d).toGrp)
    {zA : Torus (algebraMap F (Adeles F) d)} (hb : IsUnit zA.val.val.im)
    {g : GL (Fin 2) (Adeles F)} (hg : conjSL g (embed _ zA) = coordinates F (Adeles F) x) :
    (transportedMeasure V hb hg).IsHaarMeasure ∧ (transportedMeasure V hb hg).Regular ∧
      (transportedMeasure V hb hg).IsMulRightInvariant :=
  letI := V.affine
  letI := V.finiteType
  letI := V.haar
  map_haar_regular_rightInvariant V.full (centralizerEquiv hb hg) (torus_mul_comm d)

/-- Transported measures agree for transporters of a point and of its inverse. -/
theorem transportedMeasure_eq (V : AdelicVolume F (schemeTorus d).toGrp)
    {zA zA' : Torus (algebraMap F (Adeles F) d)} (hb : IsUnit zA.val.val.im)
    (hb' : IsUnit zA'.val.val.im) (hz : zA' = zA ∨ zA' = zA⁻¹)
    {g g' : GL (Fin 2) (Adeles F)}
    (hg : conjSL g (embed _ zA) = coordinates F (Adeles F) x)
    (hg' : conjSL g' (embed _ zA') = coordinates F (Adeles F) x) :
    transportedMeasure V hb' hg' = transportedMeasure V hb hg := by
  let := V.affine
  let := V.finiteType
  have := V.haar
  rcases hz with rfl | hz
  · exact map_centralizerEquiv_eq V.full hb' hg' hg
  · exact map_centralizerEquiv_inv V.full hb hb' hz hg hg'

/-- Conjugation of the point carries the transported measure along. -/
theorem transportedMeasure_twistedConj (V : AdelicVolume F (schemeTorus d).toGrp)
    {zA : Torus (algebraMap F (Adeles F) d)} (hb : IsUnit zA.val.val.im)
    {g : GL (Fin 2) (Adeles F)} (hg : conjSL g (embed _ zA) = coordinates F (Adeles F) x)
    (y : AdelicGroupPoints F (group F)) :
    transportedMeasure V hb (conjSL_twistedConj hg y) =
      (transportedMeasure V hb hg).map (twistedCentralizerConj (MonoidHom.id _) x y) := by
  let := V.affine
  let := V.finiteType
  have hcoe : ⇑(centralizerEquiv hb (conjSL_twistedConj hg y)) =
      ⇑(twistedCentralizerConj (MonoidHom.id _) x y) ∘ ⇑(centralizerEquiv hb hg) :=
    funext fun w => Subtype.ext (by
      rw [Function.comp_apply, twistedCentralizerConj_apply_coe, centralizerEquiv_apply,
        centralizerEquiv_apply, centralizerHom_conj])
  have h1 : Measurable ⇑(twistedCentralizerConj (MonoidHom.id _) x y) :=
    (map_continuous _).measurable
  have h2 : Measurable ⇑(centralizerEquiv hb hg) := (map_continuous _).measurable
  unfold transportedMeasure
  rw [Measure.map_map h1 h2, ← hcoe]

end Transport

end Langlands.Stabilization.Elliptic.SL2
