import Langlands.Ngo.Hitchin.ReductionLifting.Refinements
import Langlands.Ngo.Hitchin.ReductionLifting.Charts
import Langlands.GroupScheme.IntegralTorsorPoint

/-! # A frame on the reduction and a lift of its image -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.FppfTorsor.Excision hiding base

namespace Langlands.Ngo.Hitchin.ReductionLifting

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {S : Scheme.{u}} {U V Y Y₀ T Z : Over S} {J K : GroupScheme S}
  {D : Param.{u}} {s : Y.left ⟶ Spec D.C} {t : Y₀ ⟶ Y} {a : U ⟶ Y}
  {s₀ : Y₀.left ⟶ Spec (.of (D.C ⧸ D.I))} {P₀ : Fiber J Y₀} {Q : Fiber K Y}

lemma smooth_projection (P : Fiber J Y) [IsAffineHom J.X.hom] [Smooth J.X.hom] :
    Smooth (π P).left := by
  have : IsAffineHom ((baseChange Y.hom).obj J).X.hom :=
    MorphismProperty.pullback_snd _ _ ‹IsAffineHom J.X.hom›
  have : Smooth ((baseChange Y.hom).obj J).X.hom :=
    MorphismProperty.pullback_snd _ _ ‹Smooth J.X.hom›
  have : IsAffineHom P.X.hom := P.affine
  exact IntegralTorsorPoint.smooth_of_isIso_leftSMul _ P.X P.flat P.surjective
    inferInstance P.isIso_leftSMul

/-- A frame over the vanishing locus, evaluated on all points of that locus. -/
structure ReducedFrame (D : Param.{u}) (s : Y.left ⟶ Spec D.C) (t : Y₀ ⟶ Y)
    (P₀ : Fiber J Y₀) (a : U ⟶ Y) where
  pt : ∀ {Z : Over S} (u : Z ⟶ U), D.Vanishes (u.left ≫ a.left ≫ s) → (Z ⟶ total P₀)
  proj_eq : ∀ {Z : Over S} (u : Z ⟶ U) (h), pt u h ≫ π P₀ ≫ t = u ≫ a
  nat : ∀ {Z T : Over S} (v : T ⟶ Z) (u : Z ⟶ U) (h k), v ≫ pt u h = pt (v ≫ u) k

namespace ReducedFrame

lemma vanishes (ht : IsPullback s₀ t.left D.red s) : D.Vanishes (t.left ≫ s) := ⟨s₀, ht.w.symm⟩

private lemma factor (ht : IsPullback s₀ t.left D.red s)
    {V V₀ : Scheme.{u}} {a : V ⟶ Y.left} {a₀ : V₀ ⟶ Y₀.left} {j : V₀ ⟶ V}
    (ha : IsPullback a₀ j t.left a) {Z : Scheme.{u}} (u : Z ⟶ V)
    (h : D.Vanishes (u ≫ a ≫ s)) : ∃ v, v ≫ j = u := by
  obtain ⟨z, hz⟩ := h
  let v := ht.lift z (u ≫ a) (by rw [Category.assoc, hz])
  exact ⟨ha.lift v u (ht.lift_snd _ _ _), ha.lift_snd _ _ _⟩

/-- Choose the initial affine-source cover and a frame on its reduction. -/
theorem exists_frame [CompactSpace Y.left] [Smooth J.X.hom] [IsAffineHom J.X.hom]
    (ht : IsPullback s₀ t.left D.red s) (P₀ : Fiber J Y₀) :
    ∃ (U : Over S) (a : U ⟶ Y), IsAffine U.left ∧ Etale a.left ∧ Surjective a.left ∧
      Nonempty (ReducedFrame D s t P₀ a) := by
  have := smooth_projection P₀
  have : Surjective (π P₀).left := P₀.surjective
  obtain ⟨V, V₀, b, b₀, j, w, hv, hb, hs, pb, hw⟩ := Param.cover ht (π P₀).left
  let U := Over.mk (b ≫ Y.hom)
  let a : U ⟶ Y := Over.homMk b rfl
  have : Mono D.red := by unfold Param.red; infer_instance
  have : Mono t.left := ht.mono_snd_of_mono
  have : Mono j := pb.mono_snd_of_mono
  have aux {Z : Over S} (u : Z ⟶ U) (h : D.Vanishes (u.left ≫ a.left ≫ s)) :
      ∃ p : Z ⟶ total P₀, p ≫ π P₀ ≫ t = u ≫ a ∧
        ∃ v : Z.left ⟶ V₀, v ≫ j = u.left ∧ p.left = v ≫ w := by
    obtain ⟨v, hv⟩ := factor ht pb u.left h
    have he : (v ≫ w) ≫ (π P₀ ≫ t).left = (u ≫ a).left := by
      rw [Over.comp_left, Category.assoc, ← Category.assoc w, hw, pb.w,
        ← Category.assoc v, hv]
      rfl
    exact ⟨Over.homMk (v ≫ w) (by rw [← Over.w (π P₀ ≫ t), ← Category.assoc, he, Over.w]),
      Over.OverMorphism.ext he, v, hv, rfl⟩
  refine ⟨U, a, hv, hb, hs, ⟨⟨fun u h => (aux u h).choose, fun u h =>
    (aux u h).choose_spec.1, ?_⟩⟩⟩
  intro Z T v u h k
  obtain ⟨l, hl, el⟩ := (aux u h).choose_spec.2
  obtain ⟨m, hm, em⟩ := (aux (v ≫ u) k).choose_spec.2
  have e : v.left ≫ l = m := (cancel_mono j).mp (by rw [Category.assoc, hl, hm, Over.comp_left])
  apply Over.OverMorphism.ext
  rw [Over.comp_left, el, em, ← Category.assoc, e]

variable (p : ReducedFrame D s t P₀ a) (F : total P₀ ⟶ total Q)

def Extends (q : U ⟶ total Q) : Prop := ∀ ⦃Z : Over S⦄ (u : Z ⟶ U) (h), p.pt u h ≫ F = u ≫ q

lemma extend [IsAffine U.left] [IsAffineHom K.X.hom] [Smooth K.X.hom]
    (hF : F ≫ π Q = π P₀ ≫ t) : ∃ q, q ≫ π Q = a ∧ p.Extends F q := by
  have := smooth_projection Q
  let u := a.left ≫ s
  let j := D.inc U u
  have hj := D.vanishes_inc U u
  obtain ⟨q, hq, e⟩ := D.lift u (π Q) a (p.pt j hj ≫ F)
    (by rw [Category.assoc, hF, p.proj_eq])
  refine ⟨q, hq, ?_⟩
  intro Z v h
  obtain ⟨w, rfl⟩ := D.factors (a := v) (u := u) h
  rw [← p.nat w j hj, Category.assoc, ← e, Category.assoc w]

end ReducedFrame
end Langlands.Ngo.Hitchin.ReductionLifting
