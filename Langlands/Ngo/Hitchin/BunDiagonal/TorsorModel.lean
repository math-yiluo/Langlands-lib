import Langlands.Ngo.Hitchin.BunDiagonal.TorsorFamily
import Langlands.Ngo.Hitchin.BunSchemeDiagonal
import Langlands.Ngo.Hitchin.SectionRepresentation

/-! # The isomorphism scheme on the curve family -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgebraicSpace
open FppfTorsor FppfTorsor.ArrowDescent
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

namespace Langlands.Ngo.Hitchin.BunDiagonal

section
variable {S : Scheme.{u}} {G : GroupScheme S} (P Q : FppfTorsor G)

/-- Equivariant families are represented by an affine, locally finitely presented scheme. -/
theorem exists_model [IsAffineHom G.X.hom] :
    ∃ Y : Over S, Nonempty ((Twist.sections P Q).RepresentableBy Y) ∧
      IsAffineHom Y.hom ∧ LocallyOfFinitePresentation Y.hom := by
  obtain ⟨Y, ⟨e⟩⟩ := Twist.representable P Q
  refine ⟨Y, ⟨e⟩, ?_, (Twist.fppf e).2.1⟩
  have := P.affine
  have := Q.affine
  have hp : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) P.X.hom :=
    ⟨⟨P.surjective, P.flat⟩, inferInstance⟩
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := @IsAffineHom)
    (Twist.cartesian e) hp (isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback _ _).flip Q.affine)

end

section
variable {S : Scheme.{u}} {G : GroupScheme S} {X U V : Over S} (P Q : Obj G X)

/-- Include the group comparison and the hom-universe lift in the equivariant family equivalence. -/
def resEquiv (a : U ⟶ X) : Fam (tor P) (tor Q) (Over.mk a.left) ≃ (res a P ⟶ res a Q) :=
  (familyEquiv (tor P) (tor Q) (Over.mk a.left)).trans
    (((Functor.FullyFaithful.ofFullyFaithful (changeGroupFunctor (groupComparison G a))).homEquiv
      (X := (tor P).pullback a.left) (Y := (tor Q).pullback a.left)).trans Equiv.ulift.symm)

lemma resEquiv_left (a : U ⟶ X) (x : Fam (tor P) (tor Q) (Over.mk a.left)) :
    und (resEquiv P Q a x) = (familyMap x).left := rfl

variable {P Q}

lemma arrow_ext (a : U ⟶ X) {x y : res a P ⟶ res a Q}
    (h : und x ≫ pr a Q = und y ≫ pr a Q) : x = y := by
  apply lower_injective
  exact hom_ext_projection G a h

/-- The morphism between single pullbacks induced by refinement. -/
def refineMap (g : V ⟶ U) (a : U ⟶ X) (r : V ⟶ X) (h : g ≫ a = r) :
    Over.mk r.left ⟶ Over.mk a.left := Over.homMk g.left (congrArg (fun z => z.left) h)

lemma resEquiv_natural (g : V ⟶ U) (a : U ⟶ X) (r : V ⟶ X) (h : g ≫ a = r)
    (x : Fam (tor P) (tor Q) (Over.mk a.left)) :
    resEquiv P Q r (x.restrict (refineMap g a r h)) =
      pullHom (F := classifying G) (M₁ := P) (M₂ := Q) (f₁ := a) (f₂ := a)
        (resEquiv P Q a x) g r r h h := by
  let c := cmp g a r h P
  let d : res r P ⟶ res g (res a P) :=
    ((classifying G).mapComp' a.op.toLoc g.op.toLoc r.op.toLoc (by subst r; rfl)).hom.toNatTrans.app P
  have dc : d ≫ c = 𝟙 _ := by
    dsimp only [d, c, ArrowDescent.cmp, ArrowDescent.compare]
    rw [← Cat.Hom₂.comp_app, Iso.hom_inv_id]
    rfl
  let j := und d ≫ pr g (res a P)
  have hf : j ≫ pr a P = pr r P := by
    dsimp only [j]
    rw [Category.assoc, ← cmp_pr g a r h P, ← Category.assoc, ← und_comp, show d ≫ cmp g a r h P = _ from dc]
    exact Category.id_comp _
  have hs : j ≫ (tor (res a P)).X.hom = (tor (res r P)).X.hom ≫ g.left := by
    dsimp only [j]
    rw [Category.assoc, show pr g (res a P) ≫ (tor (res a P)).X.hom = _ from
      Limits.pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ g.left) (Over.w (lower d).iso.hom)
  apply arrow_ext r
  change und (resEquiv P Q r _) ≫ pr r Q =
    und (d ≫ rmap g (resEquiv P Q a x) ≫ cmp g a r h Q) ≫ pr r Q
  rw [und_comp, und_comp, Category.assoc, Category.assoc, cmp_pr, rmap_pr_assoc,
    resEquiv_left, resEquiv_left]
  exact (familyMap_refine (refineMap g a r h) x j hf hs).trans (Category.assoc _ _ _)

end

section
variable {S : Scheme.{u}} {G : GroupScheme S} {X : Over S} (P Q : Obj G X)

def classifyingHomIso :
    X.iteratedSliceForward.op ⋙ Twist.sections (tor P) (tor Q) ≅
      (classifying G).presheafHom P Q :=
  NatIso.ofComponents (fun Z => (resEquiv P Q Z.unop.hom).toIso) (by
    intro U V q
    apply ConcreteCategory.hom_ext
    intro x
    exact resEquiv_natural (P := P) (Q := Q) q.unop.left U.unop.hom V.unop.hom (Over.w q.unop) x)
end

open Limits WeilRestrictionBaseChange
open Langlands.CategoryTheory.StackPullback

open CategoryTheory.Bicategory in
def homReindexIso {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
    (L : C ⥤ D) (F : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{u+1,u+1}) {T : C}
    (x y : (Langlands.CategoryTheory.StackPullback.reindex L F).obj (.mk (op T))) :
    (Langlands.CategoryTheory.StackPullback.reindex L F).presheafHom x y ≅ (Over.post L).op ⋙ F.presheafHom (S := L.obj T) x y :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro A B q
    apply ConcreteCategory.hom_ext
    intro φ
    exact pullHom_reindex L F (M₁ := x) (M₂ := y)
      (f₁ := A.unop.hom) (f₂ := A.unop.hom) φ q.unop.left B.unop.hom B.unop.hom
        (Over.w q.unop) (Over.w q.unop))

section
variable {B : Scheme.{u}} (X T : Over B)

/-- The curve viewed over the scheme of parameters. -/
abbrev curve : Over T.left := Over.mk (Limits.pullback.fst T.hom X.hom)

abbrev curveTest : Over T.left ⥤ Over (family X T).left :=
  T.iteratedSliceBackward ⋙ Over.post (Over.pullback X.hom) ⋙ (family X T).iteratedSliceForward

/-- Pasting two pullback squares computes the single base change of the curve. -/
def curveTestIso : Over.pullback (curve X T).hom ≅ curveTest X T := by
  let h := (IsPullback.of_hasPullback T.hom X.hom).flip
  refine NatIso.ofComponents (fun Z => Over.isoMk ((Over.forget X.left).mapIso (testIso h Z)) ?_)
    ?_
  · change (testIso h Z).hom.left ≫ ((Over.pullback X.hom).map
        (T.iteratedSliceBackward.obj Z).hom).left = Limits.pullback.snd Z.hom _
    apply Limits.pullback.hom_ext
    · simp [Category.assoc, pullback.condition]
    · simp [Category.assoc]
  · intro U V a
    apply Over.OverMorphism.ext
    exact congrArg (fun f => f.left) ((testNatIso h).hom.naturality a)


variable (G : GroupScheme X.left) (P Q : (bunStack X G).obj (.mk (op T)))

/-- The restriction law of the stack diagonal is restriction of families. -/
def diagonalIso :
    (curveTest X T).op ⋙ Twist.sections (tor P) (tor Q) ≅
      Stacks.diagonalFiber (bunStack X G) P Q :=
  Functor.isoWhiskerLeft T.iteratedSliceBackward.op
    (Functor.isoWhiskerLeft (Over.post (Over.pullback X.hom) (X := T)).op
      (classifyingHomIso P Q) ≪≫
      (homReindexIso (Over.pullback X.hom) (classifying G) (T := T) P Q).symm)

/-- The bundle diagonal is the section presheaf of an affine scheme of finite presentation
on the curve family. -/
theorem diagonal_as_sections [IsAffineHom G.X.hom] :
    ∃ Y : Over (curve X T).left, IsAffineHom Y.hom ∧ LocallyOfFinitePresentation Y.hom ∧
      Nonempty (base (curve X T) Y ≅ Stacks.diagonalFiber (bunStack X G) P Q) := by
  have : IsAffineHom ((GroupScheme.baseChange (family X T).hom).obj G).X.hom :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback G.X.hom (family X T).hom) ‹IsAffineHom G.X.hom›
  obtain ⟨Y, ⟨e⟩, ha, hl⟩ := exists_model (tor P) (tor Q)
  let d := (Functor.RepresentableBy.equivUliftYonedaIso.{u + 1} _ _) e
  exact ⟨Y, ha, hl, ⟨Functor.isoWhiskerLeft (Over.pullback (curve X T).hom).op d ≪≫
    Functor.isoWhiskerRight (NatIso.op (curveTestIso X T)).symm _ ≪≫ diagonalIso X T G P Q⟩⟩

end

end Langlands.Ngo.Hitchin.BunDiagonal
