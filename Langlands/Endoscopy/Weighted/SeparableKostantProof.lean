import Langlands.Endoscopy.Weighted.SeparableKostant
import Langlands.Ngo.RegularOrbitProof
import Langlands.Ngo.KostantSectionProof
import Langlands.Ngo.LieRegularSemisimpleProof
import Langlands.GroupScheme.Lie.VectorActionProof
import Langlands.AlgebraicGeometry.PointTopology.SmoothSeparablyClosedDensity

/-! # Rational points of the smooth section orbit over a separably closed field -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry Langlands.GroupScheme Langlands.Ngo
open Langlands.GroupScheme.ActionStabilizer Langlands.GroupScheme.SchemeAction
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Endoscopy.Weighted

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem smooth_lift {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] [Surjective f]
    {k : Type u} [Field k] [IsSepClosed k] (x : Spec (CommRingCat.of k) ⟶ Y) :
    ∃ z, z ≫ f = x := by
  let P := Over.mk (pullback.snd f x)
  have : Smooth P.hom := inferInstanceAs (Smooth (pullback.snd f x))
  have hd := hasDenseRationalPoints_of_smooth_of_isSepClosed k P
  obtain ⟨b, _⟩ := (pullback.snd f x).surjective (IsLocalRing.closedPoint k)
  obtain ⟨_, h, _⟩ := hd.exists_mem_open isOpen_univ ⟨b, trivial⟩
  obtain ⟨s, _⟩ := Set.mem_iUnion.mp h
  have hs : s.left ≫ pullback.snd f x = 𝟙 _ := s.w
  refine ⟨s.left ≫ pullback.fst f x, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, hs]
  exact Category.id_comp x

private theorem translate {S : Scheme.{u}} {G : GroupScheme S} {Z C : Over S}
    {b : SchemeAction G Z} {ε : C ⟶ Z} {U : Z.left.Opens} {χ : Z ⟶ C}
    (h : SmoothSectionOrbit b ε U) (hb : b.hom ≫ χ = snd G.X Z ≫ χ)
    (hε : ε ≫ χ = 𝟙 C) {k : Type u} [Field k] [IsSepClosed k]
    {j : Spec (CommRingCat.of k) ⟶ S} (x : Over.mk j ⟶ Z) (hx : Set.range x.left ⊆ U) :
    ∃ g : Over.mk j ⟶ G.X, b.act g ((x ≫ χ) ≫ ε) = x := by
  obtain ⟨hr, hs, hj⟩ := h
  let f := liftToOpen U (sectionOrbit b ε) hr
  let y := liftToOpen U x hx
  obtain ⟨z, hz⟩ := smooth_lift f.left y.left
  let a : Over.mk j ⟶ G.X ⊗ C := Over.homMk z (by
    rw [← Over.w f, ← Category.assoc, hz]
    exact Over.w y)
  have ha : a ≫ f = y := Over.OverMorphism.ext hz
  have he : a ≫ sectionOrbit b ε = x := by
    rw [← liftToOpen_comp U (sectionOrbit b ε) hr, ← Category.assoc, ha]
    exact liftToOpen_comp _ _ _
  have hc : x ≫ χ = a ≫ snd G.X C := by
    rw [← he, Category.assoc, sectionOrbit_comp_of_invariant hb hε]
  refine ⟨a ≫ fst G.X C, ?_⟩
  rw [hc, Category.assoc, ← b.naturality]
  exact he

/-- Invert the translating element provided by the smooth orbit of the section. -/
theorem separableKostant : SeparableKostantStatement.{u} := by
  intro k _ _ G _ p hc ξ x hx hu χ hχ
  obtain ⟨ε, hε, _⟩ := kostantSection k G p hc χ hχ
  let b := Lie.adjointAction G
  have hb : Lie.RepresentsAdjoint G b := Lie.adjointAction_act_vectorPoints G
  have h := (regularOrbit k G p hc b hb χ hχ ε hε).2
  let H := toralVector p ξ
  let v := Lie.vectorPoints G k H
  have hreg : Set.range v.left ⊆ lieRegular p b := by
    have htop := (hχ.regularSemisimple_toral_iff hx 1).mpr hu
    rw [map_one, Module.End.one_apply] at htop
    rintro _ ⟨a, rfl⟩
    apply (lieRegularSemisimpleProof k G p hc χ hχ).1 b hb
    change a ∈ v.left ⁻¹ᵁ lieRegularSemisimple p χ
    rw [show v.left ⁻¹ᵁ lieRegularSemisimple p χ = ⊤ from htop]
    trivial
  obtain ⟨g, hg⟩ := translate (j := Spec.map (CommRingCat.ofHom (algebraMap k k))) h
    (hχ.adjoint_hom b hb) hε.1 v hreg
  let Y := (Lie.vectorPoints G k).symm ((v ≫ χ) ≫ ε)
  have hv : Lie.vectorPoints G k Y = (v ≫ χ) ≫ ε := Equiv.apply_symm_apply _ _
  have he : adjoint G k g Y = H := by
    apply (Lie.vectorPoints G k).injective
    rw [← hb, hv]
    exact hg
  refine ⟨Y, ⟨hε.mem (v ≫ χ), ?_, g⁻¹, ?_⟩, ?_⟩
  · rw [hv, Category.assoc (v ≫ χ), hε.1, Category.comp_id]
  · change adjoint G k g⁻¹ H = Y
    rw [← he, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  · rintro y ⟨hy, hyχ, _⟩
    apply (Lie.vectorPoints G k).injective
    rw [hv, show v ≫ χ = _ from hyχ, (hε.2 k y).mp hy]

end Langlands.Endoscopy.Weighted
