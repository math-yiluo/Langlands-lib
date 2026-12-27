import Langlands.Ngo.Hitchin.FrameBaseChange

/-! # Framed torsors on isomorphic families of marked tests -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

namespace FramedTorsor

variable {S : Scheme.{u}} (G : GroupScheme S) {U V W : Over S}
  {A : Over U.left} {B : Over V.left} {C : Over W.left}

/-- Restricting along two marked maps is naturally isomorphic to restricting
along any specified composite. -/
def restrictCompIso (f : U ⟶ V) (i : A.left ⟶ B.left) (hi : i ≫ B.hom = A.hom ≫ f.left)
    (g : V ⟶ W) (j : B.left ⟶ C.left) (hj : j ≫ C.hom = B.hom ≫ g.left)
    (h : U ⟶ W) (k : A.left ⟶ C.left) (hk : k ≫ C.hom = A.hom ≫ h.left)
    (e : f ≫ g = h) (d : i ≫ j = k) :
    restrict G g j hj ⋙ restrict G f i hi ≅ restrict G h k hk := by
  subst h k
  exact NatIso.ofComponents (fun P => (Groupoid.isoEquivHom _ _).symm
    (restrictComp G f i hi g j hj P)) (fun a =>
      Hom.ext ((FppfTorsor.reindexComp G f g).hom.naturality a.torsorMap))

/-- The identity comparison on framed torsors. -/
def restrictIdIso (U : Over S) (A : Over U.left) :
    restrict G (A := A) (B := A) (𝟙 U) (𝟙 A.left) (by simp) ≅ 𝟭 (Fiber G U A) :=
  NatIso.ofComponents (fun P => (Groupoid.isoEquivHom _ _).symm (restrictId G P))
    (fun a => Hom.ext ((FppfTorsor.reindexId G U).hom.naturality a.torsorMap))

/-- An isomorphism carrying one mark to the other gives an equivalence
on framed torsors, by restriction along the inverse in the opposite direction. -/
theorem restrict_isEquivalence {M : Scheme.{u}} (e : U ≅ V)
    (m : M ⟶ U.left) (n : M ⟶ V.left) (w : 𝟙 M ≫ n = m ≫ e.hom.left) :
    (restrict G (A := Over.mk m) (B := Over.mk n) e.hom (𝟙 M) w).IsEquivalence := by
  have v : 𝟙 M ≫ m = n ≫ e.inv.left := by
    rw [Category.id_comp] at w
    rw [w, Category.assoc, ← Over.comp_left, e.hom_inv_id]
    simp
  refine Functor.IsEquivalence.mk'
    (restrict G (A := Over.mk n) (B := Over.mk m) e.inv (𝟙 M) v) ?_ ?_
  · exact (restrictCompIso G (A := Over.mk n) (B := Over.mk m) (C := Over.mk n)
      e.inv (𝟙 M) v e.hom (𝟙 M) w (𝟙 V) (𝟙 M) (by simp) e.inv_hom_id (by simp) ≪≫
        restrictIdIso G V (Over.mk n)).symm
  · exact restrictCompIso G (A := Over.mk m) (B := Over.mk n) (C := Over.mk m)
      e.hom (𝟙 M) w e.inv (𝟙 M) v (𝟙 U) (𝟙 M) (by simp) e.hom_inv_id (by simp) ≪≫
        restrictIdIso G U (Over.mk m)

end FramedTorsor

namespace MarkedTests

variable {B S : Scheme.{u}} (D : MarkedTests B S) {L : Over B ⥤ Over S} (e : D.L ≅ L)

/-- Transport the marks along an isomorphism of test functors. -/
def transportTests : MarkedTests B S where
  G := D.G
  L := L
  m V := D.m V ≫ (e.hom.app V).left
  natural {V W} g := by
    rw [← Category.assoc, D.natural g, Category.assoc, ← Over.comp_left, e.hom.naturality,
      Over.comp_left, Category.assoc]

private lemma transport_mark (V : Over B) :
    𝟙 V.left ≫ (D.transportTests e).m V = D.m V ≫ (e.hom.app V).left := Category.id_comp _

/-- The original model and the one with transported marks have equivalent
framed fibres, compatibly with restriction on isomorphism classes. -/
def transportComparison : (D.transportTests e).Comparison D where
  functor V := FramedTorsor.restrict D.G (A := Over.mk (D.m V))
    (B := Over.mk ((D.transportTests e).m V)) (e.hom.app V) (𝟙 V.left) (D.transport_mark e V)
  equiv V := FramedTorsor.restrict_isEquivalence D.G (e.app V) _ _ (D.transport_mark e V)
  compat {V W} g P := by
    let h := D.L.map g ≫ e.hom.app W
    have hk : g.left ≫ (D.transportTests e).m W = D.m V ≫ h.left := by
      change g.left ≫ D.m W ≫ _ = _
      rw [← Category.assoc, D.natural g, Category.assoc, Over.comp_left]
    let i := FramedTorsor.restrictCompIso D.G (A := Over.mk (D.m V))
      (B := Over.mk ((D.transportTests e).m V)) (C := Over.mk ((D.transportTests e).m W))
      (e.hom.app V) (𝟙 V.left) (D.transport_mark e V) (L.map g) g.left
      ((D.transportTests e).natural g) h g.left hk (e.hom.naturality g).symm (Category.id_comp _)
    let j := FramedTorsor.restrictCompIso D.G (A := Over.mk (D.m V))
      (B := Over.mk (D.m W)) (C := Over.mk ((D.transportTests e).m W))
      (D.L.map g) g.left (D.natural g) (e.hom.app W) (𝟙 W.left) (D.transport_mark e W)
      h g.left hk rfl (Category.comp_id _)
    exact ⟨i.hom.app P ≫ j.inv.app P⟩

end MarkedTests
end Langlands.Ngo.Hitchin
