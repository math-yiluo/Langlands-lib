import Langlands.Ngo.Nonstandard.PairedPointedMonodromyProof

/-! # Equivariance for arbitrary sections of the twisted Weyl group -/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open CategoryTheory.CartesianMonoidalCategory
open Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory

namespace Langlands.Ngo.Nonstandard

universe u v i j y z

attribute [local instance] finite_weylGroup

set_option backward.isDefEq.respectTransparency false in
/-- Morphisms from a product with the twisted Weyl scheme are determined by
constant Weyl labels in frames and arbitrary points of the other factor. -/
private theorem weylProduct_ext {A : BasedDatum.{i,u,y}} {R : Type u} [CommRing R]
    {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of R)} {D : Type v} [Group D]
    {ρ : EtaleRightTorsor S D} {a : D →* A.datum.Aut} {M : ToralTwist f ρ a}
    (W : M.Weyl) {Y Z : Over S} {α β : W.group.X ⊗ Y ⟶ Z}
    (h : ∀ {T : Over S} (s : ρ.F.obj (op T)) (w : A.datum.weylGroup) (x : T ⟶ Y),
      lift (W.chart s (ConstantFinite.point T w)) x ≫ α =
        lift (W.chart s (ConstantFinite.point T w)) x ≫ β) : α = β := by
  apply ρ.hom_ext
  intro U k s
  obtain ⟨v, hv⟩ := (W.chart s).surjective (k ≫ fst W.group.X Y)
  let C := (ConstantFinite.group S A.datum.weylGroup).X
  let l := lift (W.chart (ρ.F.map (snd C U).op s) (fst C U)) (snd C U ≫ k ≫ snd W.group.X Y)
  have hl : l ≫ α = l ≫ β := by
    apply ConstantFinite.component_ext
    intro w
    rw [← Category.assoc, ← Category.assoc _ l β]
    dsimp only [l]
    rw [comp_lift, W.naturality, lift_fst, lift_snd_assoc, Category.id_comp]
    exact h _ _ _
  have hk : lift v (𝟙 U) ≫ l = k := by
    dsimp only [l]
    rw [comp_lift, W.naturality, lift_fst, lift_snd_assoc, Category.id_comp,
      ← Functor.map_comp_apply, ← op_comp, lift_snd, op_id, Functor.map_id_apply, hv,
      lift_comp_fst_snd]
  rw [← hk, Category.assoc, hl, Category.assoc]

/-- The paired isomorphism of Cartans intertwines the twisted Weyl actions
on all test schemes. -/
theorem pairedWeylAction {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
    (ψ : Isogeny A B) (e : A.datum.weylGroup ≃* B.datum.weylGroup)
    {R : Type u} [CommRing R] {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of R)}
    {D : Type v} [Group D] {ρ : EtaleRightTorsor S D} {a : D →* A.datum.Aut} {b : D →* B.datum.Aut}
    {M : ToralTwist f ρ a} {N : ToralTwist f ρ b} (W : M.Weyl) (V : N.Weyl)
    (g : M.space.bundle ≅ N.space.bundle) (h : M.base.bundle ≅ N.base.bundle)
    (p : W.group ≅ V.group) : PairedWeylActionStatement ψ e W V g h p := by
  intro h₂ he hgh hp T w x
  have hs : W.action.hom ≫ g.hom = (p.hom.hom.hom ⊗ₘ g.hom) ≫ V.action.hom := by
    apply weylProduct_ext (A := A) W
    intro U s u y
    rw [lift_map_assoc, hp s u, ← Category.assoc]
    exact pairedWeylAction_point ψ e W V g h h₂ he hgh s u y
  rw [SchemeAction.act, SchemeAction.act, Category.assoc, hs, lift_map_assoc]

end Langlands.Ngo.Nonstandard
