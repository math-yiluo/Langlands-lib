import Langlands.Ngo.Hitchin.DiscFrames

/-! # Transport of the open frame in a modification problem -/

noncomputable section
universe u v w z
open CategoryTheory
namespace Langlands.Ngo.Hitchin.DiscFrames

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type u} {U : Type w} [Category.{v} U] [IsGroupoid U]
  {V W : ι → Type w} [∀ i, Category.{v} (V i)] [∀ i, Category.{v} (W i)]
  {L : ∀ i, U ⥤ W i} {D : ∀ i, V i ⥤ W i} {A : U}
  {T : Type z} [Category.{v} T] (e : T ≌ Patches L D)

/-- Change the open part of a patch to the reference object using an
identification towards the reference. -/
def transport (P : Patches L D) (g : P.left ⟶ A) : Modifications L D A :=
  fun i => StructuredArrow.mk (Y := P.right i) ((L i).map (inv g) ≫ P.hom i)

/-- Compute arrows into a patch with prescribed open reference. -/
def intoPatchEquiv (P : Patches L D) (N : Modifications L D A) :
    (P ⟶ patch N) ≃ Σ g : P.left ⟶ A, transport P g ⟶ N where
  toFun f := ⟨f.left, fun i => StructuredArrow.homMk (f.right i) (by
    change ((L i).map (inv f.left) ≫ P.hom i) ≫ (D i).map (f.right i) = (N i).hom
    have h : (L i).map f.left ≫ (N i).hom = P.hom i ≫ (D i).map (f.right i) :=
      congrFun f.w i
    rw [Category.assoc, ← h, ← Category.assoc, ← (L i).map_comp, IsIso.inv_hom_id,
      (L i).map_id, Category.id_comp])⟩
  invFun f := ⟨f.1, fun i => (f.2 i).right, by
    funext i
    change (L i).map f.1 ≫ (N i).hom = P.hom i ≫ (D i).map (f.2 i).right
    have h : ((L i).map (inv f.1) ≫ P.hom i) ≫ (D i).map (f.2 i).right = (N i).hom :=
      StructuredArrow.w (f.2 i)
    rw [← h, ← Category.assoc, ← Category.assoc, ← (L i).map_comp, IsIso.hom_inv_id,
      (L i).map_id, Category.id_comp]⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical comparison of the restriction of a glued object with its reference. -/
def glueFrame (M : Modifications L D A) :
    (e.functor ⋙ away L D).obj ((glue e A).obj M) ≅ A :=
  (away L D).mapIso (e.counitIso.app (patch M))

/-- A given frame on the open reconstructs the global object by gluing. -/
def recover (Y : T) (g : (e.functor ⋙ away L D).obj Y ⟶ A) :
    (glue e A).obj (transport (e.functor.obj Y) g) ≅ Y :=
  let F : Framed L D A := StructuredArrow.mk (Y := e.functor.obj Y) (inv g)
  e.inverse.mapIso ((StructuredArrow.proj A (away L D)).mapIso (assembleIso L D A F)) ≪≫
    (e.unitIso.app Y).symm

/-- The possible frames may be indexed by any equivalent type, in particular
by trivializations of a difference torsor. -/
def intoGlueEquiv {I : Type*} (Y : T) (N : Modifications L D A)
    (c : I ≃ ((e.functor ⋙ away L D).obj Y ⟶ A)) :
    (Y ⟶ (glue e A).obj N) ≃ Σ t : I, transport (e.functor.obj Y) (c t) ⟶ N :=
  e.fullyFaithfulFunctor.homEquiv.trans
    ((Iso.homCongr (Iso.refl _) (e.counitIso.app (patch N))).trans
      ((intoPatchEquiv (e.functor.obj Y) N).trans
        (Equiv.sigmaCongrLeft (β := fun g => transport (e.functor.obj Y) g ⟶ N) c).symm))

/-- If a translation on global objects lifts a translation on the open,
then every object restricting into the translated orbit can be obtained
by translating a glued modification. -/
theorem exists_translate (Y : T) (F : T ≌ T) (H : U ≌ U)
    (i : F.functor ⋙ e.functor ⋙ away L D ≅ (e.functor ⋙ away L D) ⋙ H.functor)
    (j : (e.functor ⋙ away L D).obj Y ≅ H.functor.obj A) :
    ∃ M : Modifications L D A, Nonempty (F.functor.obj ((glue e A).obj M) ≅ Y) := by
  let B := F.inverse.obj Y
  let k : (e.functor ⋙ away L D).obj B ≅ A := H.functor.preimageIso
    ((i.app B).symm ≪≫ (e.functor ⋙ away L D).mapIso (F.counitIso.app Y) ≪≫ j)
  exact ⟨transport (e.functor.obj B) k.hom,
    ⟨F.functor.mapIso (recover e B k.hom) ≪≫ F.counitIso.app Y⟩⟩

end Langlands.Ngo.Hitchin.DiscFrames
