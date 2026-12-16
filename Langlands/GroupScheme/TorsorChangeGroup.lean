import Langlands.GroupScheme.FppfTorsor

/-! # Changing the structure group of an fppf torsor by an isomorphism -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.FppfTorsor

variable {S T : Scheme.{u}} {G H K : GroupScheme S} (P Q : FppfTorsor G)

/-- Keep the same underlying scheme, letting the new structure group act through
its isomorphism with the old one. -/
def changeGroup (e : G ≅ H) : FppfTorsor H where
  X := P.X
  action := Mod.scalarRestriction e.inv.hom.hom P.X
  flat := P.flat
  lfp := P.lfp
  surjective := P.surjective
  isIso_leftSMul := by
    let : ModObj H.X P.X := Mod.scalarRestriction e.inv.hom.hom P.X
    have : IsIso e.inv.hom.hom := (Grp.forget (Over S)).map_isIso e.inv
    have eq : ModObj.leftSMul H.X P.X = e.inv.hom.hom ▷ P.X ≫ ModObj.leftSMul G.X P.X := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [ModObj.leftSMul_fst, Category.assoc, ModObj.leftSMul_fst]
        rfl
      · simp
    rw [eq]
    infer_instance

lemma changeGroup_smul (e : G ≅ H) {Z : Over S} (h : Z ⟶ H.X)
    (x : Z ⟶ (P.changeGroup e).X) :
    h • x = (h ≫ e.inv.hom.hom) • (show Z ⟶ P.X from x) := by
  let x' : Z ⟶ P.X := x
  change lift h x' ≫ (e.inv.hom.hom ▷ P.X ≫ γ[G.X, P.X]) =
    lift (h ≫ e.inv.hom.hom) x' ≫ γ[G.X, P.X]
  rw [← Category.assoc, lift_whiskerRight]

variable {P Q}

/-- Change of group keeps the underlying isomorphism. -/
def Hom.changeGroup (a : Hom P Q) (e : G ≅ H) : Hom (P.changeGroup e) (Q.changeGroup e) where
  iso := a.iso
  equivariant h x := by
    rw [P.changeGroup_smul, Q.changeGroup_smul]
    exact a.equivariant _ _

/-- Change of structure group as a functor of groupoids. -/
def changeGroupFunctor (e : G ≅ H) : FppfTorsor G ⥤ FppfTorsor H where
  obj P := P.changeGroup e
  map a := Hom.changeGroup a e
  map_id _ := rfl
  map_comp _ _ := rfl

variable (P)

/-- Two successive changes of group act through the composite inverse. -/
def changeGroupTrans (e : G ≅ H) (d : H ≅ K) :
    Hom ((P.changeGroup e).changeGroup d) (P.changeGroup (e ≪≫ d)) where
  iso := Iso.refl P.X
  equivariant h x := by
    rw [changeGroup_smul, changeGroup_smul, changeGroup_smul]
    simp only [Iso.refl_hom, Category.assoc]
    exact (Category.comp_id _).trans
      (congrArg (fun z : _ ⟶ P.X => (h ≫ (e ≪≫ d).inv.hom.hom) • z)
        (Category.comp_id _).symm)

/-- The action obtained by changing along an isomorphism and back is the original action. -/
def changeGroupCancel (e : G ≅ H) : Hom ((P.changeGroup e).changeGroup e.symm) P where
  iso := Iso.refl P.X
  equivariant h x := by
    have he : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 G.X :=
      ((Grp.forget (Over S)).mapIso e).hom_inv_id
    rw [changeGroup_smul, changeGroup_smul]
    simp only [Iso.refl_hom, Category.comp_id, Iso.symm_inv, Category.assoc, he]
    exact (Category.comp_id _).trans
      (congrArg (fun z : _ ⟶ P.X => h • z) (Category.comp_id _).symm)

/-- Both functors returning to the original group have identity underlying components. -/
def changeGroupCancelIso (e : G ≅ H) :
    changeGroupFunctor e ⋙ changeGroupFunctor e.symm ≅ 𝟭 (FppfTorsor G) :=
  NatIso.ofComponents (fun P => (Groupoid.isoEquivHom _ _).symm (P.changeGroupCancel e)) (by
      intro P Q a
      apply Hom.ext
      change a.iso ≪≫ Iso.refl Q.X = Iso.refl P.X ≪≫ a.iso
      simp)

/-- Transport of torsors along a group isomorphism is an equivalence. -/
def changeGroupEquivalence (e : G ≅ H) : FppfTorsor G ≌ FppfTorsor H where
  functor := changeGroupFunctor e
  inverse := changeGroupFunctor e.symm
  unitIso := (changeGroupCancelIso e).symm
  counitIso := changeGroupCancelIso e.symm
  functor_unitIso_comp P := by
    apply Hom.ext
    change (Iso.refl P.X).symm ≪≫ Iso.refl P.X = Iso.refl P.X
    simp

instance (e : G ≅ H) : (changeGroupFunctor e).IsEquivalence :=
  (changeGroupEquivalence e).isEquivalence_functor

/-- The two pulled-back actions agree by naturality in the group variable. -/
def changeGroupPullback (e : G ≅ H) (b : T ⟶ S) :
    Hom ((P.changeGroup e).pullback b)
      ((P.pullback b).changeGroup ((baseChange b).mapIso e)) where
  iso := Iso.refl ((Over.pullback b).obj P.X)
  equivariant := by
    intro Z h x
    let F := Over.pullback b
    let h' : Z ⟶ F.obj H.X := h
    let x' : Z ⟶ F.obj P.X := x
    change (lift h' x' ≫ Functor.LaxMonoidal.μ F H.X P.X ≫
      F.map (e.inv.hom.hom ▷ P.X ≫ γ[G.X, P.X])) ≫ 𝟙 (F.obj P.X) =
        lift h' (x' ≫ 𝟙 (F.obj P.X)) ≫ F.map e.inv.hom.hom ▷ F.obj P.X ≫
          Functor.LaxMonoidal.μ F G.X P.X ≫ F.map γ[G.X, P.X]
    rw [Category.comp_id, Category.comp_id, F.map_comp, Functor.LaxMonoidal.μ_natural_left_assoc]

/-- Transport along an isomorphism commutes naturally with pullback of torsors. -/
def changeGroupPullbackIso (e : G ≅ H) (b : T ⟶ S) :
    changeGroupFunctor e ⋙ pullbackFunctor H b ≅
      pullbackFunctor G b ⋙ changeGroupFunctor ((baseChange b).mapIso e) :=
  NatIso.ofComponents (fun P => (Groupoid.isoEquivHom _ _).symm (P.changeGroupPullback e b)) (by
    intro P Q a
    apply Hom.ext
    change (Over.pullback b).mapIso a.iso ≪≫ Iso.refl _ =
      Iso.refl _ ≪≫ (Over.pullback b).mapIso a.iso
    simp)

end Langlands.GroupScheme.FppfTorsor
