import Langlands.GroupScheme.SchemeActionStabilizer
import Langlands.GroupScheme.SchemeActionOfPointLaws
import Langlands.AlgebraicGeometry.AlgebraicSpace.OrbitStratumActionRestrictionProof

/-! # The action of a commuting group on a universal stabilizer -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.ActionStabilizer

variable {S : Scheme.{u}} {G H : GroupScheme S} {Z : Over S}
  (b : SchemeAction G Z) (d : SchemeAction H Z)

/-- An action over the given action on `Z`, fixing the stabilizing group element. -/
def IsStabilizerScaling (a : SchemeAction H (stab b)) : Prop :=
  ∀ {T : Over S} (t : T ⟶ H.X) (i : T ⟶ stab b),
    a.act t i ≫ stabGroup b = i ≫ stabGroup b ∧ a.act t i ≫ stabProj b = d.act t (i ≫ stabProj b)

theorem stabilizerScaling
    (hc : ∀ {T : Over S} (t : T ⟶ H.X) (g : T ⟶ G.X) (x : T ⟶ Z),
      d.act t (b.act g x) = b.act g (d.act t x)) :
    ∃! a : SchemeAction H (stab b), IsStabilizerScaling b d a := by
  let s := snd H.X (stab b)
  let f := fst H.X (stab b)
  let L := stabLift b (s ≫ stabGroup b) (d.act f (s ≫ stabProj b)) (by
    rw [← hc, ← b.naturality, act_stabGroup_stabProj])
  have h₁ {T : Over S} (t : T ⟶ H.X) (i : T ⟶ stab b) :
      (lift t i ≫ L) ≫ stabGroup b = i ≫ stabGroup b := by
    simp only [L, s, Category.assoc, stabLift_stabGroup, lift_snd_assoc]
  have h₂ {T : Over S} (t : T ⟶ H.X) (i : T ⟶ stab b) :
      (lift t i ≫ L) ≫ stabProj b = d.act t (i ≫ stabProj b) := by
    simp only [L, s, f, Category.assoc, stabLift_stabProj, d.naturality, lift_fst, lift_snd_assoc]
  let a : SchemeAction H (stab b) := schemeActionOfPointLaws (H := H) L (by
    intro T i
    apply stab_hom_ext b
    · exact h₁ 1 i
    · rw [h₂, d.act_one]) (by
    intro T t t' i
    apply stab_hom_ext b
    · rw [h₁, h₁, h₁]
    · rw [h₂, h₂, h₂, d.act_mul])
  have ha : IsStabilizerScaling b d a := fun t i => ⟨h₁ t i, h₂ t i⟩
  refine ⟨a, ha, ?_⟩
  intro a' ha'
  apply ModObj.ext
  change a'.hom = a.hom
  have he : a'.act f s = a.act f s := stab_hom_ext b
    ((ha' f s).1.trans (ha f s).1.symm) ((ha' f s).2.trans (ha f s).2.symm)
  simpa only [SchemeAction.act, f, s, lift_fst_snd, Category.id_comp] using he

variable {b d} {a : SchemeAction H (stab b)} {T : Over S}

/-- The translated stabilizer is obtained from the same family by pullback. -/
theorem IsStabilizerScaling.isPullback (ha : IsStabilizerScaling b d a)
    (t : T ⟶ H.X) (x : T ⟶ Z) :
    IsPullback (a.act (pullback.snd (stabProj b) x ≫ t) (pullback.fst (stabProj b) x))
      (pullback.snd (stabProj b) x) (stabProj b) (d.act t x) := by
  refine IsPullback.of_isLimit' ⟨by rw [(ha _ _).2, pullback.condition, d.naturality]⟩ ?_
  refine PullbackCone.IsLimit.mk _ (fun s =>
    pullback.lift (a.act (s.snd ≫ t)⁻¹ s.fst) s.snd ?_) ?_ ?_ ?_
  · rw [(ha _ _).2, s.condition, d.naturality, ← d.act_mul, inv_mul_cancel, d.act_one]
  · intro s
    rw [a.naturality, pullback.lift_fst, pullback.lift_snd_assoc, ← a.act_mul,
      mul_inv_cancel, a.act_one]
  · intro s
    rw [pullback.lift_snd]
  · intro s m h₁ h₂
    apply pullback.hom_ext
    · rw [pullback.lift_fst, ← h₁, ← h₂, a.naturality, Category.assoc,
        ← a.act_mul, inv_mul_cancel, a.act_one]
    · rw [pullback.lift_snd, h₂]

open Langlands.AlgebraicGeometry.AlgebraicSpace.OrbitStratumActionRestriction in
theorem IsStabilizerScaling.dimension [LocallyOfFiniteType G.X.hom]
    (ha : IsStabilizerScaling b d a) (t : T ⟶ H.X) (x : T ⟶ Z) (z : T.left) :
    topologicalKrullDim ((stabProj b).left.fiber ((d.act t x).left z)) =
      topologicalKrullDim ((stabProj b).left.fiber (x.left z)) := by
  have : LocallyOfFiniteType ((Over.forget _).map (stabProj b)) :=
    inferInstanceAs (LocallyOfFiniteType (stabProj b).left)
  have h₁ := topologicalKrullDim_fiber_of_isPullback
    ((ha.isPullback t x).map (Over.forget _)) z
  have h₂ := topologicalKrullDim_fiber_of_isPullback
    ((IsPullback.of_hasPullback (stabProj b) x).map (Over.forget _)) z
  exact h₁.symm.trans h₂

end Langlands.GroupScheme.ActionStabilizer
