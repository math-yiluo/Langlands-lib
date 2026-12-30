import Langlands.Ngo.Hitchin.UnitPowerCopies
import Langlands.Ngo.Hitchin.UnitBunFrameNaturality
import Langlands.Ngo.Hitchin.UnitTorsorsProof
import Langlands.AlgebraicGeometry.Picard.FieldPicardStackAtlasProof

/-! # Smooth atlases for bundles under powers of the restriction of units -/

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.Stacks
open Langlands.CategoryTheory.PseudofunctorPointFiber

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

namespace UnitBun

private def isoHom {C : Type*} [Category* C] [IsGroupoid C] (M N : C) :
    (M ≅ N) ≃ (M ⟶ N) where
  toFun e := e.hom
  invFun f := asIso f
  left_inv e := by apply Iso.ext; rfl
  right_inv _ := rfl

section
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

variable {C : Type (u + 1)} [Category.{u} C]
  (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1})
  (G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1})
  [∀ S : C, IsGroupoid (F.obj (.mk (op S)))]
  [∀ S : C, IsGroupoid (G.obj (.mk (op S)))]
  {U T : C} (L : F.obj (.mk (op U))) (M : F.obj (.mk (op T)))
  (P : G.obj (.mk (op U))) (Q : G.obj (.mk (op T)))
  (φ : ∀ (S : C) (f : S ⟶ U) (g : S ⟶ T),
    ((F.map f.op.toLoc).toFunctor.obj L ⟶ (F.map g.op.toLoc).toFunctor.obj M) ≃
    ((G.map f.op.toLoc).toFunctor.obj P ⟶ (G.map g.op.toLoc).toFunctor.obj Q))

private def comparePoints (W : Over T) : Points F L M W ≃ Points G P Q W :=
  Equiv.sigmaCongrRight fun f =>
    ((isoHom _ _).trans (φ W.left f W.hom)).trans (isoHom _ _).symm

private lemma comparePoints_natural
    (hφ : ∀ (S : C) (f : S ⟶ U) (g : S ⟶ T)
      (w : (F.map f.op.toLoc).toFunctor.obj L ⟶ (F.map g.op.toLoc).toFunctor.obj M)
      (R : C) (h : R ⟶ S) (f' : R ⟶ U) (g' : R ⟶ T) (hf : h ≫ f = f') (hg : h ≫ g = g'),
      φ R f' g' (pullHom (F := F) (M₁ := L) (M₂ := M) (f₁ := f) (f₂ := g) w h f' g' hf hg) =
        pullHom (F := G) (M₁ := P) (M₂ := Q) (f₁ := f) (f₂ := g) (φ S f g w) h f' g' hf hg)
    {W W' : Over T} (q : W' ⟶ W) (x : Points F L M W) :
    comparePoints F G L M P Q φ W' (restrict F L M q x) =
      restrict G P Q q (comparePoints F G L M P Q φ W x) := by
  rcases x with ⟨f, e⟩
  refine Sigma.ext rfl (heq_of_eq (Iso.ext ?_))
  exact hφ W.left f W.hom e.hom W'.left q.left (q.left ≫ f) W'.hom rfl (Over.w q)
end

namespace Framing
variable {B : Scheme.{u}} {X Z : Over B} {p : Z ⟶ X}
  {J : CommGroupScheme X.left} {E : UnitRestriction p.left J}
  {U T : Over B} {L : line Z U} {M : line Z T}
  {P : bundle (X := X) J U} {Q : bundle (X := X) J T}
  (m : Framing p E L P) (n : Framing p E M Q)
  (A : ∀ S : Over B, UnitTorsorEquivalence (E.baseChange (unitFamilySquare p S)))
  (D : GmFrameEquivalence.{u})

local instance (Z V : Over B) : IsGroupoid ((PicardGroupoid.relative Z.hom).obj (.mk (op V))) := by
  change IsGroupoid (Core (LineBundle ((relativeSpace Z.hom).obj V)))
  infer_instance

/-- Keep the map to the chart and compare the actual isomorphisms over it. -/
def points (W : Over T) : Points (PicardGroupoid.relative Z.hom) L M W ≃
    Points (bunStack X J.toGrp) P Q W :=
  comparePoints (PicardGroupoid.relative Z.hom) (bunStack X J.toGrp) L M P Q
    (fun _ f g => m.arrows n f g A D) W

lemma points_natural {W W' : Over T} (q : W' ⟶ W)
    (x : Points (PicardGroupoid.relative Z.hom) L M W) :
    m.points n A D W' (Langlands.CategoryTheory.PseudofunctorPointFiber.restrict
      (PicardGroupoid.relative Z.hom) L M q x) =
    Langlands.CategoryTheory.PseudofunctorPointFiber.restrict (bunStack X J.toGrp) P Q q
      (m.points n A D W x) := by
  exact comparePoints_natural (PicardGroupoid.relative Z.hom) (bunStack X J.toGrp) L M P Q
    (fun _ f g => m.arrows n f g A D)
    (fun _ f g w _ h => m.arrows_natural n f g A D w h) q x

/-- The isomorphism on scheme-valued tests, accounting for the Picard universe lift. -/
def presheafIso : PicardGroupoid.pointFiberPresheaf Z.hom L.of M.of ≅
    pointFiberPresheaf (bunStack X J.toGrp) P Q :=
  NatIso.ofComponents (fun W => (Equiv.ulift.trans
    (m.points n A D (T.iteratedSliceBackward.obj W.unop))).toIso) (by
      intro W W' q
      apply ConcreteCategory.hom_ext
      intro x
      exact m.points_natural n A D (T.iteratedSliceBackward.map q.unop) x.down)

end Framing

/-- Carry a Picard chart over to the torsor groupoid. Each test torsor acquires a
framing from essential surjectivity at its own parameter scheme. -/
theorem atlas_of_picard {B : Scheme.{u}} {X Z : Over B} (p : Z ⟶ X)
    {J : CommGroupScheme X.left} (E : UnitRestriction p.left J)
    (A : ∀ S : Over B, UnitTorsorEquivalence (E.baseChange (unitFamilySquare p S)))
    (D : GmFrameEquivalence.{u}) (h : PicardGroupoid.HasLocallyFiniteTypeSmoothSchemeAtlas Z.hom) :
    HasLocallyFiniteTypeSmoothSchemeAtlas (bunStack X J.toGrp) := by
  obtain ⟨U, L, hU, hL⟩ := h
  let P := (realize p E (A U) D).functor.obj (Core.mk L)
  let m := canonical p E (A U) D (Core.mk L)
  refine ⟨U, P, hU, ?_⟩
  intro T Q
  let F := realize p E (A T) D
  let M := F.inverse.obj Q
  let n := (canonical p E (A T) D M).transport (F.counitIso.inv.app Q)
  obtain ⟨R, ⟨i⟩, hR, hS⟩ := hL T M.of
  exact ⟨R, ⟨i ≪≫ m.presheafIso n A D⟩, hR, hS⟩

theorem atlas {k : Type u} [Field k] {X Z : Over (Spec (.of k))} [IsProper X.hom]
    (p : Z ⟶ X) [IsFinite p.left] [Flat p.left] [LocallyOfFinitePresentation p.left]
    {J : CommGroupScheme X.left} [IsAffineHom J.X.hom] [Smooth J.X.hom]
    (E : UnitRestriction p.left J) : HasLocallyFiniteTypeSmoothSchemeAtlas (bunStack X J.toGrp) := by
  have hZ : IsProper Z.hom := by rw [← Over.w p]; infer_instance
  exact atlas_of_picard p E (E.familyEquivalence p unitTorsorStatement)
    GmFrame.gmFrameEquivalence (fieldPicardStackAtlas k Z hZ)

end UnitBun

/-- Use the disjoint union indexed by a finite set of coordinates and apply the
single-cover comparison of actual point fibres. -/
theorem unitPowerBunAtlas : UnitPowerBunAtlasStatement.{u,v} := by
  intro k _ X _ Z p _ _ _ J K _ _ I _ E C
  let q := UnitPower.copies p (Fintype.card I)
  have hq : IsFinite q := UnitPower.finite_copies p _
  have hflat : Flat q := IsZariskiLocalAtSource.sigmaDesc (P := @Flat) (fun _ => inferInstance)
  have hfp : LocallyOfFinitePresentation q := IsZariskiLocalAtSource.sigmaDesc
    (P := @LocallyOfFinitePresentation) (fun _ => inferInstance)
  have : IsAffineHom K.X.hom := C.affine
  have : Smooth K.X.hom := C.smooth
  let r : Over.mk (q ≫ X.hom) ⟶ X := Over.homMk q rfl
  have : IsFinite r.left := hq
  have : Flat r.left := hflat
  have : LocallyOfFinitePresentation r.left := hfp
  exact UnitBun.atlas r (UnitPower.restriction C E)

end Langlands.Ngo.Hitchin
