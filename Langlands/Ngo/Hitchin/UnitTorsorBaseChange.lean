import Langlands.Ngo.Hitchin.SpectralPicard
import Langlands.GroupScheme.TorsorPullbackComparison

/-! # Cartesian base change of the restriction of multiplicative torsors -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.AlgebraicGeometry.AlgebraicSpace.WeilRestrictionBaseChange
open Langlands.AlgebraicGeometry.Picard
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.UnitTorsorEquivalence

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {Y Z Y' Z' : Scheme.{u}} {p : Z ⟶ Y} {p' : Z' ⟶ Y'} {q : Z' ⟶ Z} {b : Y' ⟶ Y}
  {J : CommGroupScheme Y} {J' : CommGroupScheme Y'}
  {E : UnitRestriction p J} {E' : UnitRestriction p' J'}
  (F : UnitTorsorEquivalence E) (F' : UnitTorsorEquivalence E')
  (h : IsPullback q p' p b) (i : (baseChange b).obj J.toGrp ≅ J'.toGrp)
  (hi : ∀ (T : Over Y') (g : T ⟶ ((baseChange b).obj J.toGrp).X),
    E'.points T (g ≫ i.hom.hom.hom) = (E.baseChange h).points T g)
  (P : GmTorsor Z)

include hi in
private theorem units_change (T : Over Y') (g : T ⟶ J'.X) :
    baseChangePointsEquiv q (Gm Z).toGrp ((Over.pullback p').obj T)
      (E'.gmPoints T g ≫ (Gm.baseChangeIso q).inv.hom.hom) =
    (testIso h T).hom ≫ E.gmPoints ((Over.map b).obj T)
      (baseChangePointsEquiv b J.toGrp T (g ≫ i.inv.hom.hom)) := by
  apply (Gm.pointsEquiv Z _).injective
  rw [← Gm.baseChangeUnitsEquiv_apply, ← Gm.pointsEquiv_baseChangeIso_hom,
    Gm.pointsEquiv_naturality Z (testIso h T).hom, Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id]
  have w := hi T (g ≫ i.inv.hom.hom)
  rw [Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id] at w
  simp only [Grp.id_hom_hom, Category.comp_id] at w ⊢
  simp only [UnitRestriction.gmPoints, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  exact w

/-- The point of the original torsor represented by a point of the restriction
of its pullback. -/
private def evalPull (T : Over Y') :
    (T ⟶ (F'.equiv.functor.obj ((GmTorsor.pull q).obj P)).X) ≃
      ((Over.map q).obj ((Over.pullback p').obj T) ⟶ P.X) :=
  (F'.points _ T).trans (P.pullbackPointsEquiv q _)

private theorem evalPull_natural {T U : Over Y'} (a : U ⟶ T)
    (y : T ⟶ (F'.equiv.functor.obj ((GmTorsor.pull q).obj P)).X) :
    evalPull F' P U (a ≫ y) = (Over.map q).map ((Over.pullback p').map a) ≫
      evalPull F' P T y := by
  rw [evalPull, Equiv.trans_apply, F'.restrict]
  exact P.pullbackPointsEquiv_naturality q _ _

private def fromPull {T : Over Y'} (x : T ⟶ ((F.equiv.functor.obj P).pullback b).X) :
    T ⟶ (F'.equiv.functor.obj ((GmTorsor.pull q).obj P)).X :=
  (evalPull F' P T).symm ((testIso h T).hom ≫ F.points P _
    ((F.equiv.functor.obj P).pullbackPointsEquiv b T x))

private theorem fromPull_natural {T U : Over Y'} (a : U ⟶ T)
    (x : T ⟶ ((F.equiv.functor.obj P).pullback b).X) :
    a ≫ fromPull F F' h P x = fromPull F F' h P (a ≫ x) := by
  apply (evalPull F' P U).injective
  rw [evalPull_natural, fromPull, Equiv.apply_symm_apply, fromPull, Equiv.apply_symm_apply,
    pullbackPointsEquiv_naturality, F.restrict, ← Category.assoc, ← Category.assoc]
  exact congrArg (fun f => f ≫ _) ((testNatIso h).hom.naturality a)

include hi in
private theorem fromPull_scalar {T : Over Y'} (g : T ⟶ J'.X)
    (x : T ⟶ (((F.equiv.functor.obj P).pullback b).changeGroup i).X) :
    fromPull F F' h P (g • x) = g • fromPull F F' h P x := by
  apply (evalPull F' P T).injective
  rw [fromPull, Equiv.apply_symm_apply, changeGroup_smul, pullbackPointsEquiv_smul,
    F.scalar, ModObj.comp_smul, ← units_change h i hi]
  symm
  let y := F'.points ((GmTorsor.pull q).obj P) T (fromPull F F' h P x)
  rw [evalPull, Equiv.trans_apply, F'.scalar]
  have w := (P.pullback q).changeGroup_smul (Gm.baseChangeIso q) (E'.gmPoints T g) y
  erw [w, pullbackPointsEquiv_smul]
  congr 1
  exact (evalPull (q := q) F' P T).apply_symm_apply _

/-- On torsors the base-change map is equivariant for the prescribed identification
of the pulled back group with the new group of units. -/
def pullMap : ((F.equiv.functor.obj P).pullback b).changeGroup i ⟶
    F'.equiv.functor.obj ((GmTorsor.pull q).obj P) := by
  let l : (((F.equiv.functor.obj P).pullback b).changeGroup i).EquivariantMap
      (F'.equiv.functor.obj ((GmTorsor.pull q).obj P)).X :=
    { hom := fromPull F F' h P (𝟙 _)
      equivariant := by
        intro T g x
        rw [fromPull_natural, fromPull_natural, Category.comp_id, Category.comp_id]
        exact fromPull_scalar F F' h i hi P g x }
  exact l.toHom

/-- Evaluating the comparison amounts to transporting the test and evaluating
on the original base. -/
theorem pullMap_points {T : Over Y'} (x : T ⟶ ((F.equiv.functor.obj P).pullback b).X) :
    P.pullbackPointsEquiv q _ (F'.points ((GmTorsor.pull q).obj P) T
      (x ≫ (pullMap F F' h i hi P).iso.hom)) =
    (testIso h T).hom ≫ F.points P _ ((F.equiv.functor.obj P).pullbackPointsEquiv b T x) := by
  change evalPull F' P T (x ≫ fromPull F F' h P (𝟙 _)) = _
  rw [fromPull_natural, Category.comp_id, fromPull, Equiv.apply_symm_apply]

theorem pullMap_naturality {P Q : GmTorsor Z} (a : P ⟶ Q) :
    ((F.equiv.functor.map a).pullback b).changeGroup i ≫ pullMap F F' h i hi Q =
    pullMap F F' h i hi P ≫ F'.equiv.functor.map ((GmTorsor.pull q).map a) := by
  apply Hom.ext
  apply Iso.ext
  apply (evalPull (q := q) F' Q _).injective
  change Q.pullbackPointsEquiv q _ (F'.points ((GmTorsor.pull q).obj Q) _
    (((F.equiv.functor.map a).pullback b).iso.hom ≫ (pullMap F F' h i hi Q).iso.hom)) =
    Q.pullbackPointsEquiv q _ (F'.points ((GmTorsor.pull q).obj Q) _
      ((pullMap F F' h i hi P).iso.hom ≫ (F'.equiv.functor.map ((GmTorsor.pull q).map a)).iso.hom))
  rw [pullMap_points, F'.map]
  erw [P.pullbackPointsEquiv_map q a]
  have hp := pullMap_points F F' h i hi P (𝟙 _)
  rw [Category.id_comp] at hp
  erw [hp, Category.assoc, ← F.map]
  have ha := (F.equiv.functor.obj P).pullbackPointsEquiv_map b (F.equiv.functor.map a) (𝟙 _)
  rw [Category.id_comp] at ha
  rw [ha]

/-- Restriction of multiplicative torsors commutes with pullback, naturally
in the torsor, for any compatible identification of groups of units. -/
def pullIso : F.equiv.functor ⋙ pullbackFunctor J.toGrp b ⋙ changeGroupFunctor i ≅
    GmTorsor.pull q ⋙ F'.equiv.functor :=
  NatIso.ofComponents (fun P => asIso (pullMap F F' h i hi P))
    (fun a => pullMap_naturality F F' h i hi a)

include hi in
/-- Comparison on ordinary Picard classes after pulling back a torsor. -/
theorem toClass_pull (L : GmFrameEquivalence.{u}) (R : FppfTorsor J.toGrp) :
    F'.toClass L ((R.pullback b).changeGroup i) =
    Langlands.AlgebraicGeometry.Picard.Group.pullback q (F.toClass L R) := by
  let P := F.equiv.inverse.obj R
  let a := ((F.equiv.counitIso.inv.app R).pullback b).changeGroup i
  exact ((F'.toClass_eq_iff L _ _).mpr ⟨asIso (a ≫ pullMap F F' h i hi P)⟩).trans
    ((F'.toClass_restrict L _).trans (L.toClass_pull q P))

private def changeRefl {S : Scheme.{u}} {G : GroupScheme S} (R : FppfTorsor G) :
    R ⟶ R.changeGroup (Iso.refl G) where
  iso := Iso.refl _
  equivariant g x := by
    refine Eq.trans ?_ (R.changeGroup_smul (Iso.refl G) g (x ≫ 𝟙 R.X)).symm
    change (g • x) ≫ 𝟙 _ = (g ≫ 𝟙 _) • (x ≫ 𝟙 _)
    rw [Category.comp_id, Category.comp_id, Category.comp_id]

private def changeReflIso {S : Scheme.{u}} (G : GroupScheme S) :
    𝟭 (FppfTorsor G) ≅ changeGroupFunctor (Iso.refl G) :=
  NatIso.ofComponents (fun R => asIso (changeRefl R)) (by
    intro P Q a
    apply Hom.ext
    apply Iso.ext
    exact (Category.comp_id a.iso.hom).trans (Category.id_comp a.iso.hom).symm)

/-- The cartesian comparison using the canonical base change of the group of units. -/
def baseChangeIso (G : UnitTorsorEquivalence (E.baseChange h)) :
    F.equiv.functor ⋙ pullbackFunctor J.toGrp b ≅ GmTorsor.pull q ⋙ G.equiv.functor :=
  (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft _ (changeReflIso _) ≪≫
    Functor.associator _ _ _ ≪≫
    pullIso F G h (Iso.refl _) (by
      intro T g
      change (E.baseChange h).points T (g ≫ 𝟙 _) = _
      rw [Category.comp_id])

/-- A change of base also commutes with passing from lines to restricted frames. -/
def linesBaseChangeIso (G : UnitTorsorEquivalence (E.baseChange h)) (L : GmFrameEquivalence.{u}) :
    (F.lines L).functor ⋙ pullbackFunctor J.toGrp b ≅
      PicardGroupoid.pullback q ⋙ (G.lines L).functor :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (F.baseChangeIso h G) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (L.pullIso q).symm _ ≪≫ Functor.associator _ _ _

theorem toClass_baseChange (G : UnitTorsorEquivalence (E.baseChange h)) (L : GmFrameEquivalence.{u})
    (R : FppfTorsor J.toGrp) : G.toClass L (R.pullback b) =
      Langlands.AlgebraicGeometry.Picard.Group.pullback q (F.toClass L R) := by
  let P := F.equiv.inverse.obj R
  let a := (F.equiv.counitIso.inv.app R).pullback b
  exact ((G.toClass_eq_iff L _ _).mpr ⟨asIso a ≪≫ (F.baseChangeIso h G).app P⟩).trans
    ((G.toClass_restrict L _).trans (L.toClass_pull q P))

end Langlands.Ngo.Hitchin.UnitTorsorEquivalence
