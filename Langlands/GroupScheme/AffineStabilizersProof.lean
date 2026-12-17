import Langlands.GroupScheme.AffineStabilizers
import Langlands.GroupScheme.AlgClosedFiniteKernelHomIsogeny

/-! # Pullback of the scheme of stabilizers -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.Functor.OplaxMonoidal

namespace Langlands.GroupScheme

open ActionStabilizer

variable {S T : Scheme.{u}} {G : GroupScheme S} {X : Over S} (a : SchemeAction G X) (b : T ⟶ S)

set_option maxHeartbeats 900000 in
private theorem map_graph :
    (Over.pullback b).map (graph a) ≫ δ (Over.pullback b) X X =
      δ (Over.pullback b) G.X X ≫ graph (Lie.pullAction b a) := by
  let : ModObj G.X X := a
  have hg : graph (Lie.pullAction b a) =
      Functor.LaxMonoidal.μ (Over.pullback b) G.X X ≫
        (Over.pullback b).map (graph a) ≫ δ (Over.pullback b) X X :=
    MonoidalActionMap.mapped_leftSMul (Over.pullback b) G.X X
  rw [hg]
  simp only [Functor.Monoidal.δ_μ_assoc]

set_option maxHeartbeats 900000 in
/-- The stabilizer projection of the pulled-back action is the image
of the original projection under the pullback functor, up to isomorphism. -/
theorem ActionStabilizer.pullback_stab :
    ∃ e : (Over.pullback b).obj (stab a) ≅ stab (Lie.pullAction b a),
      e.hom ≫ stabProj (Lie.pullAction b a) = (Over.pullback b).map (stabProj a) := by
  let F := Over.pullback b
  let D := lift (𝟙 X) (𝟙 X)
  have h : IsPullback (F.map (pullback.fst (graph a) D) ≫ δ F G.X X)
      (F.map (stabProj a)) (graph (Lie.pullAction b a)) (lift (𝟙 (F.obj X)) (𝟙 (F.obj X))) := by
    refine ((IsPullback.of_hasPullback (graph a) D).map F).of_iso
      (Iso.refl _) (asIso (δ F G.X X)) (Iso.refl _) (asIso (δ F X X))
      (by simp) (by simp [stabProj, D]) (map_graph a b) ?_
    simp [D, lift_δ]
  exact ⟨h.isoPullback, h.isoPullback_hom_snd⟩

/-- Both ways of taking the stabilizer of a point over the new base
yield isomorphic schemes over the test scheme. -/
theorem ActionStabilizer.pullback_fibre
    (Y : Scheme.{u}) (x : Y ⟶ ((Over.pullback b).obj X).left) :
    ∃ i : pullback (stabProj (Lie.pullAction b a)).left x ≅
        pullback (stabProj a).left (x ≫ pullback.fst X.hom b),
      i.hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  obtain ⟨e, he⟩ := pullback_stab a b
  have h : IsPullback (e.inv.left ≫ pullback.fst (stab a).hom b)
      (stabProj (Lie.pullAction b a)).left (stabProj a).left (pullback.fst X.hom b) := by
    refine (HomIsogeny.baseChange_isPullback b (stabProj a)).of_iso
      ((Over.forget T).mapIso e) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ?_ ?_ (by simp) (by simp)
    · simp [← Over.comp_left_assoc]
    · simp only [← he, Over.comp_left, Iso.refl_hom, Category.comp_id]
      rfl
  have hf := (IsPullback.of_hasPullback (stabProj (Lie.pullAction b a)).left x).paste_horiz h
  exact ⟨hf.isoPullback, hf.isoPullback_hom_snd⟩

variable {a} in
theorem SchemeAction.HasAffineStabilizers.baseChange
    (ha : a.HasAffineStabilizers) : (Lie.pullAction b a).HasAffineStabilizers := by
  intro K _ _ x
  obtain ⟨e, _⟩ := ActionStabilizer.pullback_fibre a b _ x
  exact (IsAffine.iff_of_isIso e.hom).mpr (ha K _)

theorem affineStabilizers : AffineStabilizersStatement.{u} := by
  intro S G X a T b
  exact ⟨pullback_stab a b, pullback_fibre a b, fun ha => ha.baseChange b⟩

end Langlands.GroupScheme
