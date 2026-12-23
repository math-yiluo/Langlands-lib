import Langlands.Ngo.Hitchin.DiscQuotient

/-! # Restricting framed translation to the discs -/

noncomputable section
universe u v w
open CategoryTheory

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

namespace DiscFrames

variable {ι : Type u} {U : Type w} [Category.{v} U]
  {V W : ι → Type w} [∀ i, Category.{v} (V i)] [∀ i, Category.{v} (W i)]
  (L : ∀ i, U ⥤ W i) (D : ∀ i, V i ⥤ W i) (P : U)

/-- Restrict a framed patch to the discs, carrying its open frame to the punctures. -/
def separateFunctor : Framed L D P ⥤ Modifications L D P where
  obj := separate L D P
  map {x y} f i := StructuredArrow.homMk (f.right.right i) (by
    change ((L i).map x.hom ≫ x.right.hom i) ≫ (D i).map (f.right.right i) =
      (L i).map y.hom ≫ y.right.hom i
    have hw : (L i).map f.right.left ≫ y.right.hom i =
        x.right.hom i ≫ (D i).map (f.right.right i) := congrFun f.right.w i
    rw [Category.assoc, ← hw, ← Category.assoc, ← Functor.map_comp]
    exact congrArg (fun g => (L i).map g ≫ y.right.hom i) (StructuredArrow.w f))
  map_id _ := by funext i; exact StructuredArrow.hom_ext _ _ rfl
  map_comp _ _ := by funext i; exact StructuredArrow.hom_ext _ _ rfl

/-- Separation recovers each original modification, including the puncture map. -/
def assembleSeparate : assemble L D P ⋙ separateFunctor L D P ≅
    𝟭 (Modifications L D P) := by
  refine NatIso.ofComponents (fun M => ?_) ?_
  · refine ⟨fun i => StructuredArrow.homMk (𝟙 (M i).right) ?_,
      fun i => StructuredArrow.homMk (𝟙 (M i).right) ?_, ?_, ?_⟩
    · change ((L i).map (𝟙 P) ≫ (M i).hom) ≫ (D i).map (𝟙 _) = (M i).hom
      simp
    · change (M i).hom ≫ (D i).map (𝟙 _) = (L i).map (𝟙 P) ≫ (M i).hom
      simp
    · funext i; exact StructuredArrow.hom_ext _ _ (Category.id_comp (𝟙 (M i).right))
    · funext i; exact StructuredArrow.hom_ext _ _ (Category.id_comp (𝟙 (M i).right))
  · intro M N f
    funext i
    apply StructuredArrow.hom_ext
    exact (Category.comp_id (f i).right).trans (Category.id_comp _).symm

variable {L D P} {T : Type w} [Category.{v} T] (p : T ≌ Patches L D)

/-- Restrict a global object to one disc with the puncture identification
induced by its given open frame. -/
def onDisc (Q : T) (f : P ⟶ (p.functor.obj Q).left) (i : ι) :
    StructuredArrow ((L i).obj P) (D i) :=
  StructuredArrow.mk (Y := (p.functor.obj Q).right i)
    ((L i).map f ≫ (p.functor.obj Q).hom i)

/-- Each modification agrees with the framed restriction of its gluing. -/
def glueDisc (M : Modifications L D P) (i : ι) :
    M i ≅ onDisc p ((glue p P).obj M) (glueFrame p M).inv i := by
  let k := ((assembleSeparate L D P).app M).symm ≪≫
    (separateFunctor L D P).mapIso ((framedGlueIso p P).app M).symm
  exact ⟨k.hom i, k.inv i, congrFun k.hom_inv_id i, congrFun k.inv_hom_id i⟩

end DiscFrames

namespace DiscProduct.FramedAction
open DiscFrames

variable {ι κ : Type u} {Y Z T U : Type (u+1)} [Category.{u} Y] [Category.{u} Z]
  [Category.{u} T] [Category.{u} U] [IsGroupoid U]
  {V W : ι → Type (u+1)} [∀ i, Category.{u} (V i)] [∀ i, Category.{u} (W i)]
  {V' W' : κ → Type (u+1)} [∀ i, Category.{u} (V' i)] [∀ i, Category.{u} (W' i)]
  {L : ∀ i, Z ⥤ W i} {D : ∀ i, V i ⥤ W i}
  {L' : ∀ i, U ⥤ W' i} {D' : ∀ i, V' i ⥤ W' i}
  {A : Z} {P : U} {t : Y × T ⥤ T}
  (e : Y ≌ Patches L D) (p : T ≌ Patches L' D')
  (B : FramedAction (onOpen e) (onOpen p) A P t)

local notation "d" => Functor.asEquivalence (framedGlue p P)
local notation "res" => StructuredArrow.pre P p.functor (away L' D')

/-- Glue both tuples and form their global translate with the induced frame. -/
def globalTranslate := ((framedGlue e A).prod (framedGlue p P)) ⋙ B.lift

/-- Assembly of the local translate agrees with the patches of the global
translate, compatibly with the chosen frame. -/
def patchComparison : act e d B ⋙ assemble L' D' P ≅ globalTranslate e p B ⋙ res :=
  Functor.isoWhiskerLeft (act e d B) (framedGlueIso p P).symm ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (globalTranslate e p B) (d).counitIso) res

/-- The local action can be computed by restricting the globally twisted
object and precomposing each transition map with the translated open frame. -/
def discComparison : act e d B ≅ globalTranslate e p B ⋙ res ⋙ separateFunctor L' D' P :=
  Functor.isoWhiskerLeft (act e d B) (assembleSeparate L' D' P).symm ≪≫
    Functor.isoWhiskerRight (patchComparison e p B) (separateFunctor L' D' P)

/-- At an individual puncture the frame is obtained by the frame action
on the two gluing identifications, followed by the global transition map. -/
def actDisc (X : Modifications L D A) (M : Modifications L' D' P) (i : κ) :
    ((act e d B).obj (X, M)) i ≅
      onDisc p (t.obj ((DiscFrames.glue e A).obj X, (DiscFrames.glue p P).obj M))
        (B.identify _ _ (glueFrame p M).inv (glueFrame e X).inv) i := by
  let k := (discComparison e p B).app (X, M)
  exact ⟨k.hom i, k.inv i, congrFun k.hom_inv_id i, congrFun k.inv_hom_id i⟩

end DiscProduct.FramedAction
end Langlands.Ngo.Hitchin
