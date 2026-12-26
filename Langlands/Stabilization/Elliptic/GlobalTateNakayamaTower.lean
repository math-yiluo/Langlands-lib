import Langlands.GroupScheme.Torus.CocharacterFieldValue

/-! # Cocharacter values on a tower of fields, with algebra coefficients

For fields `F ⊆ E ⊆ M` and an `M`-algebra `R`, extending a cocharacter of `T_E` to `T_M`
does not change its value at a unit of `R`. -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Elliptic.GlobalTateNakayama

open Langlands.GroupScheme Langlands.GroupScheme.cocharacterLattice
open Langlands.GroupScheme.StarActionFiniteStage

variable (F E M : Type u) [Field F] [Field E] [Field M]
  [Algebra F E] [Algebra F M] [Algebra E M] [IsScalarTower F E M]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (R : Type u) [CommRing R] [Algebra F R] [Algebra E R] [Algebra M R]
  [IsScalarTower F E R] [IsScalarTower E M R] [IsScalarTower F M R]

local notation "b" => algebraBaseMap F E
local notation "j" => algebraBaseMap E M
local notation "c" => algebraBaseMap F M
local notation "hc" => Lie.algebraBaseMap_tower (k := F) (K := E) (L := M)
local notation "TE" => Functor.obj (CommGroupScheme.baseChange b) T
local notation "TM" => Functor.obj (CommGroupScheme.baseChange c) T
local notation "iso" => towerIsoOf b j T c hc

theorem groupTowerIsoOf_inv_fst_algebra {S U V : Scheme.{u}} (b' : U ⟶ S) (j' : V ⟶ U)
    (G : GroupScheme S) (c' : V ⟶ S) (hc' : j' ≫ b' = c') :
    (groupTowerIsoOf b' j' c' hc' G).inv.hom.hom.left ≫ pullback.fst G.X.hom c' =
      pullback.fst (pullback.snd G.X.hom b') j' ≫ pullback.fst G.X.hom b' := by
  subst c'
  rw [groupTowerIsoOf, eqToIso_refl, Iso.refl_trans]
  exact baseChangeCompIso_inv_fst b' j' G

omit [Algebra F M] [IsScalarTower F E M] [Algebra M R] [IsScalarTower E M R]
  [IsScalarTower F M R] in
theorem cocharacterValue_left_algebra
    (ν : (Gm (Spec (CommRingCat.of E))).toGrp ⟶ (GroupScheme.baseChange b).obj T.toGrp)
    (a : Rˣ) :
    (WeilGm.cocharacterValue F E T ν R a).left =
      ((Gm.algebraPointsEquiv (R := CommRingCat.of E) R).symm a).left ≫
        ν.hom.hom.left ≫ pullback.fst T.X.hom b := by
  change (Lie.affineBaseChangeEquiv F E T.toGrp R
    ((Gm.algebraPointsEquiv (R := CommRingCat.of E) R).symm a ≫ ν.hom.hom)).left = _
  simp only [Lie.affineBaseChangeEquiv_left, Over.comp_left, Category.assoc]

theorem groupHom_congr_towerIso_symm_algebra
    (ν : cocharacterLattice ((CommGroupScheme.baseChange j).obj TE)) :
    CommGroupScheme.groupHom (cocharacterLattice.congr (iso).symm ν) =
      CommGroupScheme.groupHom ν ≫ (groupTowerIsoOf b j c hc T.toGrp).inv := by
  change CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom (iso).inv = _
  rw [groupHom_towerIsoOf_inv]

/-- Projecting a cocharacter evaluation through the direct base change gives its
evaluation through the iterated base change, at a unit of an algebra. -/
theorem cocharacterValue_towerIso_algebra
    (ν : cocharacterLattice ((CommGroupScheme.baseChange j).obj TE)) (a : Rˣ) :
    WeilGm.cocharacterValue F M T
        (CommGroupScheme.groupHom (cocharacterLattice.congr (iso).symm ν)) R a =
      Lie.affineBaseChangeEquiv F E T.toGrp R
        (WeilGm.cocharacterValue E M TE (CommGroupScheme.groupHom ν) R a) := by
  apply Over.OverMorphism.ext
  rw [cocharacterValue_left_algebra F M T R, Lie.affineBaseChangeEquiv_left,
    cocharacterValue_left_algebra E M TE R,
    groupHom_congr_towerIso_symm_algebra, Grp.comp_hom_hom, Over.comp_left]
  simp only [Category.assoc, groupTowerIsoOf_inv_fst_algebra]
  rfl

omit [Algebra F M] [IsScalarTower F E M] [Algebra F R] [IsScalarTower F E R]
  [IsScalarTower F M R] in
theorem cocharacterValue_baseChange_algebra (ν : cocharacterLattice TE) (a : Rˣ) :
    WeilGm.cocharacterValue E M TE (CommGroupScheme.groupHom
      (cocharacterLattice.baseChange j TE ν)) R a =
      (Gm.algebraPointsEquiv (R := CommRingCat.of E) R).symm a ≫
        (CommGroupScheme.groupHom ν).hom.hom := by
  let U := (algSpec (CommRingCat.of M)).obj (op (CommAlgCat.of M R))
  let V := (algSpec (CommRingCat.of E)).obj (op (CommAlgCat.of E R))
  let x := (Gm.algebraPointsEquiv (R := CommRingCat.of M) R).symm a
  let y := (Gm.algebraPointsEquiv (R := CommRingCat.of E) R).symm a
  let t := (Lie.affineBaseTestIso E M R).inv
  have hx : t ≫ (Gm.pointsEquiv _ ((Over.map j).obj U)).symm (Gm.pointsEquiv _ U x) = y := by
    apply (Gm.pointsEquiv (Spec (CommRingCat.of E)) V).injective
    rw [Gm.pointsEquiv_naturality, MulEquiv.apply_symm_apply]
    apply Units.ext
    apply (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.injective
    change (Scheme.ΓSpecIso (CommRingCat.of R)).hom
       (Units.map t.left.appTop.hom.toMonoidHom (Gm.pointsEquiv _ U x)).val = _
    have ht : t.left = 𝟙 (Spec (CommRingCat.of R)) := rfl
    rw [ht, Scheme.Hom.id_appTop]
    change (Gm.algebraPointsEquiv (R := CommRingCat.of M) R x : R) =
      (Gm.algebraPointsEquiv (R := CommRingCat.of E) R y : R)
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  change t ≫ baseChangePointsEquiv j (TE).toGrp U
      (x ≫ (CommGroupScheme.groupHom (cocharacterLattice.baseChange j TE ν)).hom.hom) =
    y ≫ (CommGroupScheme.groupHom ν).hom.hom
  rw [cocharacterLattice.baseChange_points, ← Category.assoc, hx]

omit [Algebra M R] [IsScalarTower E M R] [IsScalarTower F M R] in
theorem cocharacterValue_apply_algebra
    (ν : (Gm (Spec (CommRingCat.of E))).toGrp ⟶ (GroupScheme.baseChange b).obj T.toGrp)
    (a : Rˣ) :
    WeilGm.cocharacterValue F E T ν R a =
      Lie.affineBaseChangeEquiv F E T.toGrp R
        ((Gm.algebraPointsEquiv (R := CommRingCat.of E) R).symm a ≫ ν.hom.hom) := rfl

/-- Extending a cocharacter along a tower of fields `F ⊆ E ⊆ M` preserves its value at
every unit of an `M`-algebra. -/
theorem cocharacterValue_towerExtension_algebra (ν : cocharacterLattice TE) (a : Rˣ) :
    WeilGm.cocharacterValue F M T (CommGroupScheme.groupHom (towerExtension F E M T ν)) R a =
      WeilGm.cocharacterValue F E T (CommGroupScheme.groupHom ν) R a := by
  let νM := cocharacterLattice.baseChange j TE ν
  have hν : towerExtension F E M T ν = cocharacterLattice.congr (iso).symm νM := rfl
  calc
    _ = WeilGm.cocharacterValue F M T
        (CommGroupScheme.groupHom (cocharacterLattice.congr (iso).symm νM)) R a :=
      congrArg (fun ψ : cocharacterLattice TM =>
        WeilGm.cocharacterValue F M T (CommGroupScheme.groupHom ψ) R a) hν
    _ = Lie.affineBaseChangeEquiv F E T.toGrp R
        (WeilGm.cocharacterValue E M TE (CommGroupScheme.groupHom νM) R a) :=
      cocharacterValue_towerIso_algebra F E M T R νM a
    _ = _ := (congrArg (fun p : Lie.AffinePoints (TE).toGrp R =>
      Lie.affineBaseChangeEquiv F E T.toGrp R p)
        (cocharacterValue_baseChange_algebra F E M T R ν a)).trans
      (cocharacterValue_apply_algebra F E T R (CommGroupScheme.groupHom ν) a).symm

end Langlands.Stabilization.Elliptic.GlobalTateNakayama
