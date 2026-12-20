import Langlands.GroupScheme.SectionOrbitStabilizerProof
import Langlands.AlgebraicGeometry.PointTopology.AdicSmoothPointLifting

/-! # Conjugacy near a section of a smooth orbit map -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop.AdicOrbit

open Langlands.AlgebraicGeometry.PointTopology ActionStabilizer

variable {R : Type u} [CommRing R] (I : Ideal R) [IsAdicComplete I R]

/-- Inclusion of the reduction modulo the ideal of definition. -/
abbrev reduction : Spec (CommRingCat.of (R ⧸ I)) ⟶ Spec (CommRingCat.of R) :=
  Spec.algebraMap R (R ⧸ I)

private theorem lift_scheme {X Y : Scheme.{u}} (p : X ⟶ Y) [Smooth p] [IsAffineHom p]
    (t : Spec (CommRingCat.of R) ⟶ X) (y : Spec (CommRingCat.of R) ⟶ Y)
    (h : reduction I ≫ y = reduction I ≫ t ≫ p) :
    ∃ s : Spec (CommRingCat.of R) ⟶ X, s ≫ p = y ∧ reduction I ≫ s = reduction I ≫ t := by
  let P := Over.mk (Limits.pullback.snd p y)
  have : IsAffine P.left := by
    change IsAffine (Limits.pullback p y)
    exact isAffine_of_isAffineHom (Limits.pullback.snd p y)
  have : Smooth P.hom := inferInstanceAs (Smooth (Limits.pullback.snd p y))
  let q : RingPoint R P (R ⧸ I) := Over.homMk
    (Limits.pullback.lift (reduction I ≫ t) (reduction I) (by rw [Category.assoc, h]))
    (Limits.pullback.lift_snd _ _ _)
  obtain ⟨s, hs⟩ := surjective_changeRing_of_isAdicComplete R P R I q
  change ringTestMap R (Ideal.Quotient.mkₐ R I) ≫ s = q at hs
  have h1 : s.left ≫ Limits.pullback.snd p y = 𝟙 _ := by
    refine (Over.w s).trans ?_
    exact Spec.map_id _
  refine ⟨s.left ≫ Limits.pullback.fst p y, ?_, ?_⟩
  · rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, h1]
    exact Category.id_comp y
  · have h2 : reduction I ≫ s.left = q.left := congrArg Over.Hom.left hs
    rw [← Category.assoc, h2]
    exact Limits.pullback.lift_fst _ _ _

variable {S : Scheme.{u}} {r : Spec (CommRingCat.of R) ⟶ S}

theorem lift_over {X Y : Over S} (p : X ⟶ Y) [Smooth p.left] [IsAffineHom p.left]
    (t : Over.mk r ⟶ X) (y : Over.mk r ⟶ Y)
    (h : reduction I ≫ y.left = reduction I ≫ (t ≫ p).left) :
    ∃ s : Over.mk r ⟶ X, s ≫ p = y ∧ reduction I ≫ s.left = reduction I ≫ t.left := by
  obtain ⟨s, hs, he⟩ := lift_scheme I p.left t.left y.left h
  have hw : s ≫ X.hom = r := by
    rw [← Over.w p, ← Category.assoc, hs, Over.w y]
    rfl
  exact ⟨Over.homMk s hw, Over.OverMorphism.ext hs, he⟩

variable {G : GroupScheme S} {Z C : Over S} (b : SchemeAction G Z)
  (χ : Z ⟶ C) (ε : C ⟶ Z)
  (hχ : b.hom ≫ χ = snd G.X Z ≫ χ) (hε : ε ≫ χ = 𝟙 C)
  [Smooth (sectionOrbit b ε).left] [IsAffineHom (sectionOrbit b ε).left]
  (a : Over.mk r ⟶ C) (y : Over.mk r ⟶ Z) (ha : y ≫ χ = a)
  (hy : reduction I ≫ y.left = reduction I ≫ (a ≫ ε).left)

include hχ hε ha hy in
/-- A lift of the identity transporter, with the invariant fixing the
parameter of the lifted point on the section orbit. -/
theorem exists_conjugator :
    ∃ g : Over.mk r ⟶ G.X, b.act g (a ≫ ε) = y ∧
      reduction I ≫ g.left = reduction I ≫ (1 : Over.mk r ⟶ G.X).left := by
  let t := lift (1 : Over.mk r ⟶ G.X) a
  have ht : t ≫ sectionOrbit b ε = a ≫ ε := by
    rw [sectionOrbit, b.naturality, lift_fst, lift_snd_assoc, b.act_one]
  obtain ⟨s, hs, he⟩ := lift_over I (sectionOrbit b ε) t y (by rw [ht, hy])
  have h2 : s ≫ snd G.X C = a := by
    rw [← sectionOrbit_comp b χ ε hχ hε, ← Category.assoc, hs, ha]
  refine ⟨s ≫ fst G.X C, ?_, ?_⟩
  · rw [sectionOrbit, b.naturality, ← Category.assoc s, h2] at hs
    exact hs
  · rw [Over.comp_left, ← Category.assoc, he, Category.assoc, ← Over.comp_left]
    exact congrArg (fun f : Over.mk r ⟶ G.X => reduction I ≫ f.left) (lift_fst _ _)

/-- The selected integral element carrying the reference vector to `y`. -/
def conjugator : Over.mk r ⟶ G.X :=
  (exists_conjugator I b χ ε hχ hε a y ha hy).choose

theorem conjugator_act :
    b.act (conjugator I b χ ε hχ hε a y ha hy) (a ≫ ε) = y :=
  (exists_conjugator I b χ ε hχ hε a y ha hy).choose_spec.1

theorem conjugator_reduction :
    reduction I ≫ (conjugator I b χ ε hχ hε a y ha hy).left =
      reduction I ≫ (1 : Over.mk r ⟶ G.X).left :=
  (exists_conjugator I b χ ε hχ hε a y ha hy).choose_spec.2

end Langlands.GroupScheme.Loop.AdicOrbit
