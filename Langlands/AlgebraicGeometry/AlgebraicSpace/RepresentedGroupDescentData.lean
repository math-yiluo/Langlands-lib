import Langlands.AlgebraicGeometry.AlgebraicSpace.SpaceBaseChangeComparison
import Langlands.GroupScheme.Descent.Data

/-! # Čech isomorphisms from a group presheaf's representation -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AlgebraicGeometry.AlgebraicSpace.RepresentedGroupDescent

open Langlands.GroupScheme
open Langlands.GroupScheme.Descent (pullbackComparison pullHom)

variable {B S : Scheme.{u}} (p : S ⟶ B) {G : (Over B)ᵒᵖ ⥤ GrpCat.{u + 1}}

/-- A natural scheme representation of the restricted underlying presheaf gives a
representation of the underlying presheaf of the restricted group functor. -/
def representation {F : Presheaf B} (α : G ⋙ forget GrpCat.{u + 1} ≅ F)
    {P : Over S} (e : (schemeYoneda S).obj P ≅ (restrictPresheaf p).obj F) :
    (((Over.map p).op ⋙ G) ⋙ forget GrpCat.{u + 1}).RepresentableBy P :=
  (Functor.RepresentableBy.equivUliftYonedaIso.{u + 1} _ _).symm
    (e ≪≫ (Functor.isoWhiskerLeft (Over.map p).op α).symm)

variable {P : Over S}
  (repr : (((Over.map p).op ⋙ G) ⋙ forget GrpCat.{u + 1}).RepresentableBy P)

/-- The represented group scheme, with operations induced by the given group functor. -/
def groupScheme : GroupScheme S :=
  letI := GrpObj.ofRepresentableBy P ((Over.map p).op ⋙ G) repr
  Grp.mk P

/-- Scheme-valued points of the representing group scheme agree
multiplicatively with the points of the original group presheaf. -/
def points (U : Over S) :
    (U ⟶ (groupScheme p repr).X) ≃* G.obj (op ((Over.map p).obj U)) := by
  letI : GrpObj P := GrpObj.ofRepresentableBy P ((Over.map p).op ⋙ G) repr
  let e : (U ⟶ P) ≃* G.obj (op ((Over.map p).obj U)) :=
    { toEquiv := repr.homEquiv
      map_mul' := fun x y => by
        change repr.homEquiv' (lift x y ≫ repr.homEquiv'.symm
          (repr.homEquiv' (fst P P) * repr.homEquiv' (snd P P))) =
            repr.homEquiv' x * repr.homEquiv' y
        rw [repr.homEquiv'_comp, Equiv.apply_symm_apply]
        change G.map ((Over.map p).map (lift x y)).op
            (repr.homEquiv' (fst P P) * repr.homEquiv' (snd P P)) =
              repr.homEquiv' x * repr.homEquiv' y
        rw [map_mul]
        have hx := repr.homEquiv'_comp (lift x y) (fst P P)
        have hy := repr.homEquiv'_comp (lift x y) (snd P P)
        rw [lift_fst] at hx
        rw [lift_snd] at hy
        exact congrArg₂ (· * ·) hx.symm hy.symm }
  exact e

variable {T : Scheme.{u}} {q : T ⟶ S} {c : T ⟶ B}

/-- A point after further base change is evaluated on the same test viewed
over the original base. The identification is multiplicative. -/
def pointComparison (h : q ≫ p = c) (U : Over T) :
    (U ⟶ ((GroupScheme.baseChange q).obj (groupScheme p repr)).X) ≃* G.obj (op ((Over.map c).obj U)) :=
  ((baseChangePointsEquiv q (groupScheme p repr) U).trans (points p repr _)).trans
    (G.mapIso (BaseChangeComparison.overIso p q c h U).op).groupIsoToMulEquiv

theorem pointComparison_apply (h : q ≫ p = c) (U : Over T)
    (x : U ⟶ ((GroupScheme.baseChange q).obj (groupScheme p repr)).X) :
    pointComparison p repr h U x =
      G.map (BaseChangeComparison.overIso p q c h U).hom.op
        (repr.homEquiv (baseChangePointsEquiv q (groupScheme p repr) U x)) := rfl

theorem pointComparison_natural (h : q ≫ p = c) {U V : Over T} (e : U ⟶ V)
    (x : V ⟶ ((GroupScheme.baseChange q).obj (groupScheme p repr)).X) :
    pointComparison p repr h U (e ≫ x) =
      G.map ((Over.map c).map e).op (pointComparison p repr h V x) := by
  rw [pointComparison_apply, pointComparison_apply, baseChangePointsEquiv_naturality]
  let z : (Over.map q).obj V ⟶ P := baseChangePointsEquiv q (groupScheme p repr) V x
  change G.map _ (repr.homEquiv ((Over.map q).map e ≫ z)) =
    G.map _ (G.map _ (repr.homEquiv z))
  rw [repr.homEquiv_comp]
  have hw :
      (BaseChangeComparison.overIso p q c h U).hom ≫ (Over.map p).map ((Over.map q).map e) =
        (Over.map c).map e ≫ (BaseChangeComparison.overIso p q c h V).hom := by
    apply Over.OverMorphism.ext
    simp
  change G.map (BaseChangeComparison.overIso p q c h U).hom.op
      (G.map ((Over.map p).map ((Over.map q).map e)).op (repr.homEquiv z)) =
    G.map ((Over.map c).map e).op
      (G.map (BaseChangeComparison.overIso p q c h V).hom.op (repr.homEquiv z))
  simp only [← G.map_comp_apply, ← op_comp, hw]

variable {q₁ q₂ : T ⟶ S}

private def pointTransitionIso (h₁ : q₁ ≫ p = c) (h₂ : q₂ ≫ p = c) :
    yonedaGrp.obj ((GroupScheme.baseChange q₁).obj (groupScheme p repr)) ≅
      yonedaGrp.obj ((GroupScheme.baseChange q₂).obj (groupScheme p repr)) :=
  NatIso.ofComponents (fun U =>
    ((pointComparison p repr h₁ U.unop).trans (pointComparison p repr h₂ U.unop).symm).toGrpIso)
    (by
      intro U V a
      ext x
      apply (pointComparison p repr h₂ V.unop).injective
      change pointComparison p repr h₂ V.unop
          ((pointComparison p repr h₂ V.unop).symm
            (pointComparison p repr h₁ V.unop (a.unop ≫ x))) =
        pointComparison p repr h₂ V.unop (a.unop ≫
          (pointComparison p repr h₂ U.unop).symm (pointComparison p repr h₁ U.unop x))
      rw [MulEquiv.apply_symm_apply, pointComparison_natural p repr h₂,
        MulEquiv.apply_symm_apply, pointComparison_natural p repr h₁])

/-- Two pullbacks over the same composite base map are canonically isomorphic,
through their representation of the same original points. -/
def transitionIso (h₁ : q₁ ≫ p = c) (h₂ : q₂ ≫ p = c) :
    (GroupScheme.baseChange q₁).obj (groupScheme p repr) ≅
      (GroupScheme.baseChange q₂).obj (groupScheme p repr) :=
  yonedaGrp.preimageIso (pointTransitionIso p repr h₁ h₂)

theorem pointComparison_transition (h₁ : q₁ ≫ p = c) (h₂ : q₂ ≫ p = c) (U : Over T)
    (x : U ⟶ ((GroupScheme.baseChange q₁).obj (groupScheme p repr)).X) :
    pointComparison p repr h₂ U (x ≫ (transitionIso p repr h₁ h₂).hom.hom.hom) =
      pointComparison p repr h₁ U x := by
  have h := Functor.map_preimage yonedaGrp (pointTransitionIso p repr h₁ h₂).hom
  have hx := ConcreteCategory.congr_hom (NatTrans.congr_app h (op U)) x
  change x ≫ (transitionIso p repr h₁ h₂).hom.hom.hom =
    (pointComparison p repr h₂ U).symm (pointComparison p repr h₁ U x) at hx
  rw [hx, MulEquiv.apply_symm_apply]

private theorem pointComparison_comp {T' : Scheme.{u}} (k : T' ⟶ T)
    {q' : T' ⟶ S} {c' : T' ⟶ B} (hq : k ≫ q = q') (hc : k ≫ c = c')
    (h : q ≫ p = c) (h' : q' ≫ p = c') (U : Over T')
    (x : U ⟶ ((GroupScheme.baseChange q').obj (groupScheme p repr)).X) :
    pointComparison p repr h' U x =
      G.map (BaseChangeComparison.overIso c k c' hc U).hom.op
        (pointComparison p repr h ((Over.map k).obj U)
          (baseChangePointsEquiv k ((GroupScheme.baseChange q).obj (groupScheme p repr)) U
            (x ≫ (pullbackComparison q k q' hq (groupScheme p repr)).inv.hom.hom))) := by
  let C := groupScheme p repr
  let y := baseChangePointsEquiv k ((GroupScheme.baseChange q).obj C) U
    (x ≫ (pullbackComparison q k q' hq C).inv.hom.hom)
  let j := (BaseChangeComparison.overIso q k q' hq U).hom
  have hx : j ≫ baseChangePointsEquiv q C ((Over.map k).obj U) y =
      baseChangePointsEquiv q' C U x := by
    apply Over.OverMorphism.ext
    simp only [Over.comp_left, j, BaseChangeComparison.overIso_hom_left, Category.id_comp,
      y, baseChangePointsEquiv_left, Category.assoc, Descent.pullbackComparison_inv_fst]
  rw [pointComparison_apply, pointComparison_apply]
  let z : (Over.map q).obj ((Over.map k).obj U) ⟶ P :=
    baseChangePointsEquiv q C ((Over.map k).obj U) y
  let z' : (Over.map q').obj U ⟶ P := baseChangePointsEquiv q' C U x
  have hz : j ≫ z = z' := hx
  change G.map _ (repr.homEquiv z') = G.map _ (G.map _ (repr.homEquiv z))
  rw [← hz, repr.homEquiv_comp]
  have hw :
      (BaseChangeComparison.overIso p q' c' h' U).hom ≫ (Over.map p).map j =
        (BaseChangeComparison.overIso c k c' hc U).hom ≫
          (BaseChangeComparison.overIso p q c h ((Over.map k).obj U)).hom := by
    apply Over.OverMorphism.ext
    simp [j]
  change G.map (BaseChangeComparison.overIso p q' c' h' U).hom.op
      (G.map ((Over.map p).map j).op (repr.homEquiv z)) =
    G.map (BaseChangeComparison.overIso c k c' hc U).hom.op
      (G.map (BaseChangeComparison.overIso p q c h ((Over.map k).obj U)).hom.op (repr.homEquiv z))
  simp only [← G.map_comp_apply, ← op_comp, hw]

private theorem pointComparison_pullTransition {T' : Scheme.{u}} (k : T' ⟶ T)
    {q₁' q₂' : T' ⟶ S} {c' : T' ⟶ B}
    (hq₁ : k ≫ q₁ = q₁') (hq₂ : k ≫ q₂ = q₂') (hc : k ≫ c = c')
    (h₁ : q₁ ≫ p = c) (h₂ : q₂ ≫ p = c) (h₁' : q₁' ≫ p = c') (h₂' : q₂' ≫ p = c')
    (U : Over T') (x : U ⟶ ((GroupScheme.baseChange q₁').obj (groupScheme p repr)).X) :
    pointComparison p repr h₂' U
      (x ≫ (pullHom k hq₁ hq₂ (transitionIso p repr h₁ h₂).hom).hom.hom) =
        pointComparison p repr h₁' U x := by
  let C := groupScheme p repr
  let i₁ := pullbackComparison q₁ k q₁' hq₁ C
  let i₂ := pullbackComparison q₂ k q₂' hq₂ C
  let a := (transitionIso p repr h₁ h₂).hom
  have hi₂ : i₂.hom.hom.hom ≫ i₂.inv.hom.hom = 𝟙 _ :=
    congrArg (fun f => f.hom.hom) i₂.hom_inv_id
  have hcancel :
      (x ≫ (pullHom k hq₁ hq₂ a).hom.hom) ≫ i₂.inv.hom.hom =
        (x ≫ i₁.inv.hom.hom) ≫ ((GroupScheme.baseChange k).map a).hom.hom := by
    change (x ≫ (i₁.inv ≫ (GroupScheme.baseChange k).map a ≫ i₂.hom).hom.hom) ≫ i₂.inv.hom.hom = _
    simp only [Grp.comp_hom_hom, Category.assoc, hi₂]
    exact congrArg (fun f => x ≫ i₁.inv.hom.hom ≫ f)
      (Category.comp_id (((GroupScheme.baseChange k).map a).hom.hom))
  rw [pointComparison_comp p repr k hq₂ hc h₂ h₂',
    pointComparison_comp p repr k hq₁ hc h₁ h₁', hcancel, baseChangePointsEquiv_comp,
    pointComparison_transition]

/-- The two representations on the double overlap give an actual Čech
datum on the representing group scheme. -/
def datum : Descent.Datum p (groupScheme p repr) := by
  let c := Descent.fst p ≫ p
  have h₁ : Descent.fst p ≫ p = c := rfl
  have h₂ : Descent.snd p ≫ p = c := pullback.condition.symm
  let overlap := transitionIso p repr h₁ h₂
  refine ⟨overlap, ?_⟩
  let C := groupScheme p repr
  let c' := Descent.p1 p ≫ p
  have h1' : Descent.p1 p ≫ p = c' := rfl
  have h2' : Descent.p2 p ≫ p = c' := by
    change (Descent.p12 p ≫ Descent.snd p) ≫ p = (Descent.p12 p ≫ Descent.fst p) ≫ p
    rw [Category.assoc, Category.assoc, pullback.condition]
  have h3' : Descent.p3 p ≫ p = c' := by
    change (Descent.p23 p ≫ Descent.snd p) ≫ p = c'
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, Descent.p23_fst, h2']
  have hc23 : Descent.p23 p ≫ c = c' := by
    change Descent.p23 p ≫ Descent.fst p ≫ p = c'
    rw [← Category.assoc, Descent.p23_fst, h2']
  have hc13 : Descent.p13 p ≫ c = c' := by
    change Descent.p13 p ≫ Descent.fst p ≫ p = c'
    rw [← Category.assoc, Descent.p13_fst]
  let U := ((GroupScheme.baseChange (Descent.p1 p)).obj C).X
  have h12 := pointComparison_pullTransition p repr (Descent.p12 p)
    (rfl : Descent.p12 p ≫ Descent.fst p = Descent.p1 p)
    (rfl : Descent.p12 p ≫ Descent.snd p = Descent.p2 p)
    (Category.assoc _ _ _).symm h₁ h₂ h1' h2' U (𝟙 U)
  have h23 := pointComparison_pullTransition p repr (Descent.p23 p)
    (Descent.p23_fst p)
    (rfl : Descent.p23 p ≫ Descent.snd p = Descent.p3 p)
    hc23 h₁ h₂ h2' h3' U (Descent.iso12 overlap).hom.hom.hom
  have h13 := pointComparison_pullTransition p repr (Descent.p13 p)
    (Descent.p13_fst p) (Descent.p13_snd p)
    hc13 h₁ h₂ h1' h3' U (𝟙 U)
  apply Grp.hom_ext
  apply (pointComparison p repr h3' U).injective
  simpa only [Grp.comp_hom_hom, Descent.pullIso_hom, Category.id_comp, overlap] using
    h23.trans (h12.trans h13.symm)

end Langlands.AlgebraicGeometry.AlgebraicSpace.RepresentedGroupDescent
