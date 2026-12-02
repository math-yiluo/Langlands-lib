import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CondensedGeometricFiberFrobeniusSequence
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.GaloisActionUnitTransportInputs
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.GaloisTraceInfinite.UnitTransport

/-! # The geometric-fibre Frobenius as restriction along the automorphism -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

private lemma transportAut_ofCompIso_eq {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] {L : C ⥤ D} {R : D ⥤ C} {T : D ⥤ D}
    [T.IsEquivalence] (e : L ⋙ T ≅ L) (a : L ⊣ R) (M : C) :
    IsoAlgebra.transportAut e a ((IsoAlgebra.ofCompIso e).obj M) =
      a.unit.app (R.obj (L.obj M)) ≫ R.map
        (e.inv.app (R.obj (L.obj M)) ≫ T.map (a.counit.app (L.obj M)) ≫ e.hom.app M) := by
  rw [IsoAlgebra.transportAut, IsoAlgebra.aut_eq_str_hom, IsoAlgebra.mapOfNatIso_obj_str]
  change (IsoAlgebra.mateIso a (IsoAlgebra.exchangeIso e)).hom.app (L.obj M) ≫ R.map (e.hom.app M) = _
  rw [← IsoAlgebra.mateEquiv_natTrans_eq_mateIso_hom]
  simp only [mateEquiv_apply, IsoAlgebra.exchangeIso, TwoSquare.mk, Iso.trans_inv, Iso.symm_inv,
    NatTrans.comp_app, Functor.comp_obj, Functor.id_obj, Functor.rightUnitor_inv_app,
    Functor.leftUnitor_hom_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_map, Category.id_comp,
    Category.comp_id, Category.assoc, ← R.map_comp]

private lemma transportAut_ofCompIso_whisker_eq {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] {L : C ⥤ D} {R : D ⥤ C} {S T : D ⥤ D}
    [T.IsEquivalence] (d : L ⋙ S ≅ L) (b : S ≅ T) (a : L ⊣ R) (M : C) :
    let e := Functor.isoWhiskerLeft L b.symm ≪≫ d
    IsoAlgebra.transportAut e a ((IsoAlgebra.ofCompIso e).obj M) =
      a.unit.app (R.obj (L.obj M)) ≫ R.map
        (d.inv.app (R.obj (L.obj M)) ≫ S.map (a.counit.app (L.obj M)) ≫ d.hom.app M) := by
  dsimp only
  rw [transportAut_ofCompIso_eq]
  let N := R.obj (L.obj M)
  let ε := a.counit.app (L.obj M)
  refine congrArg (fun h ↦ a.unit.app N ≫ R.map h) ?_
  change (d.inv.app N ≫ b.hom.app (L.obj N)) ≫ T.map ε ≫
      (b.inv.app (L.obj M) ≫ d.hom.app M) =
    d.inv.app N ≫ S.map ε ≫ d.hom.app M
  simp only [Category.assoc]
  rw [← reassoc_of% b.hom.naturality ε, Iso.hom_inv_id_app_assoc]

private lemma transportAut_ofCompIso_whisker_eq_of_transpose {C D : Type*} [Category* C]
    [Category* D] [Abelian C] [Abelian D] {L : C ⥤ D} {R : D ⥤ C} {S T : D ⥤ D}
    [T.IsEquivalence] (d : L ⋙ S ≅ L) (c : L ≅ L ⋙ S) (hd : d.symm = c)
    (b : S ≅ T) (a : L ⊣ R) (M : C) (τ : R.obj (L.obj M) ⟶ R.obj (L.obj M))
    (hτ : τ = a.unit.app (R.obj (L.obj M)) ≫ R.map
        (c.hom.app (R.obj (L.obj M)) ≫ S.map (a.counit.app (L.obj M)) ≫ c.inv.app M)) :
    let e := Functor.isoWhiskerLeft L b.symm ≪≫ d
    IsoAlgebra.transportAut e a ((IsoAlgebra.ofCompIso e).obj M) = τ := by
  subst c
  exact (transportAut_ofCompIso_whisker_eq d b a M).trans hτ.symm

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

private theorem transportAut_of_iso_over_eq_unitTransport {X Y : Scheme.{u}} (p : Y ⟶ X)
    (s : Y ≅ Y) (hs : s.hom ≫ p = p) [(lowerStar Λ s.inv).IsEquivalence]
    (M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)) :
    let d := (upperStarComp Λ s.hom p).symm ≪≫ upperStarCongr Λ hs
    let e := Functor.isoWhiskerLeft (upperStar Λ p) (upperStarIsoLowerStarInv Λ s).symm ≪≫ d
    IsoAlgebra.transportAut e (upperStarLowerStarAdjunction Λ p) ((IsoAlgebra.ofCompIso e).obj M) =
      (unitTransport Λ s.hom hs hs).app M := by
  intro d e
  let c := upperStarCongr Λ hs.symm ≪≫ upperStarComp Λ s.hom p
  have hcongr {f g : Y ⟶ X} (h : f = g) :
      (upperStarCongr Λ h).symm = upperStarCongr Λ h.symm := by
    subst g
    rfl
  have hd : d.symm = c := by
    unfold d c
    rw [Iso.trans_symm, Iso.symm_symm_eq, hcongr]
  exact transportAut_ofCompIso_whisker_eq_of_transpose d c hd (upperStarIsoLowerStarInv Λ s)
    (upperStarLowerStarAdjunction Λ p) M _ (unitTransport_app_eq Λ s.hom p hs M)

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (t : X ⟶ Spec (.of k))

/-- The transported automorphism in the Frobenius sequence is the unit transport along
geometric Galois Frobenius. -/
theorem transportAut_geometricFiberWeilLowerStar_eq_unitTransport
    (M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)) :
    IsoAlgebra.transportAut (geometricFiberProjLowerStarFrobeniusIso Λ t)
      (upperStarLowerStarAdjunction Λ t.geometricFiberProj)
      ((geometricFiberWeilLowerStar Λ t).obj M) =
    (unitTransport Λ t.geometricGaloisFrobenius.asIso.hom
      t.geometricGaloisFrobenius_hom_comp_geometricFiberProj
      t.geometricGaloisFrobenius_hom_comp_geometricFiberProj).app M :=
  transportAut_of_iso_over_eq_unitTransport Λ t.geometricFiberProj t.geometricGaloisFrobenius.asIso
    t.geometricGaloisFrobenius_hom_comp_geometricFiberProj M

section UnderlyingSheaf

variable {X Y : Scheme.{u}} (p : Y ⟶ X) [WeaklyEtale p]
  (M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))

/-- Identify the underlying abelian sheaf of `p_*p^*M` with restriction to the base changes
of pro-étale objects along `p`. -/
def pullPushRestrictionIso :
    ((p)_*⟦Λ⟧.obj ((p)^*⟦Λ⟧.obj M)).X ≅
      (p)_*[Ab.{u + 1}].obj ((localizationRestriction Ab.{u + 1} p inferInstance).obj M.X) :=
  (p)_*[Ab.{u + 1}].mapIso
    (((upperStarForgetIso Λ p).app M).symm ≪≫ (upperStarIsoRestriction p).app M.X)

/-- Under `pullPushRestrictionIso`, the unit is restriction along the base-change projection. -/
theorem unit_comp_pullPushRestrictionIso :
    (Mod.forget _).map ((upperStarLowerStarAdjunction Λ p).unit.app M) ≫
        (pullPushRestrictionIso Λ p M).hom =
      (localizationRestrictionLowerStarAdjunction Ab.{u + 1} p inferInstance).unit.app M.X := by
  let R := (p)_*[Ab.{u + 1}]
  let F : (p)^*[Ab.{u + 1}].obj M.X ≅ ((p)^*⟦Λ⟧.obj M).X :=
    (upperStarForgetIso Λ p).app M
  let G := (upperStarIsoRestriction p).app M.X
  rw [forget_map_unit_app]
  change ((ProEtale.upperStarLowerStarAdjunction Ab.{u + 1} p).unit.app M.X ≫ R.map F.hom) ≫
      R.map (F.inv ≫ G.hom) = _
  rw [Category.assoc, ← R.map_comp, F.hom_inv_id_assoc]
  exact upperStarLowerStarAdjunction_unit_app_comp p M.X

/-- Under `pullPushRestrictionIso`, unit transport over the base is restriction along the
induced map of base changes. -/
theorem unitTransport_comp_pullPushRestrictionIso (s : Y ⟶ Y) (hs : s ≫ p = p) :
    (Mod.forget _).map ((unitTransport Λ s hs hs).app M) ≫ (pullPushRestrictionIso Λ p M).hom =
      (pullPushRestrictionIso Λ p M).hom ≫ (restrictionHom p p s hs).app M.X := by
  let R := (p)_*[Ab.{u + 1}]
  let F : (p)^*[Ab.{u + 1}].obj M.X ≅ ((p)^*⟦Λ⟧.obj M).X :=
    (upperStarForgetIso Λ p).app M
  let B := (localizationRestriction Ab.{u + 1} p inferInstance).obj M.X
  let G : (p)^*[Ab.{u + 1}].obj M.X ≅ B := (upperStarIsoRestriction p).app M.X
  let r : R.obj B ⟶ R.obj B := (restrictionHom p p s hs).app M.X
  rw [forget_map_unitTransport_app_eq, upperStarLowerStarHom]
  change (R.map F.inv ≫ (R.map G.hom ≫ r ≫ R.map G.inv) ≫ R.map F.hom) ≫
      R.map (F.inv ≫ G.hom) = R.map (F.inv ≫ G.hom) ≫ r
  simp only [Category.assoc]
  rw [← R.map_comp, F.hom_inv_id_assoc, ← R.map_comp, G.inv_hom_id, R.map_id, Category.comp_id,
    ← R.map_comp_assoc]

end UnderlyingSheaf

end Langlands.Henniart.Laumon
