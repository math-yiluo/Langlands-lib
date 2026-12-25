import Langlands.GroupScheme.Torus.InvariantBound
import Langlands.GroupScheme.HomogeneousQuotientComparison
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-! # Descent of invariant values on a locally lifted orbit -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.CommutativeAlgebra.StronglyGraded

namespace Langlands.GroupScheme.CharacterAction

set_option backward.isDefEq.respectTransparency false

private theorem descend_projection {S : Scheme.{u}} {X Y Z T U W : Over S}
    (q : X ⟶ Y) (r : X ⟶ Z)
    (hf : ∀ (V : Over S) (a b : V ⟶ X), a ≫ r = b ≫ r → a ≫ q = b ≫ q)
    (i : W ⟶ T) (x : W ⟶ X) (z : T ⟶ Z) (hx : x ≫ r = i ≫ z)
    (p : U ⟶ T) [Flat p.left] [Surjective p.left] [LocallyOfFinitePresentation p.left]
    (u : U ⟶ X) (hu : u ≫ r = p ≫ z) : ∃ d : T ⟶ Y, x ≫ q = i ≫ d := by
  have h (V : Over S) (a b : V ⟶ U) (hab : a ≫ p = b ≫ p) :
      a ≫ u ≫ q = b ≫ u ≫ q := by
    rw [← Category.assoc, ← Category.assoc]
    apply hf
    rw [Category.assoc, Category.assoc, hu, ← Category.assoc, hab, Category.assoc]
  let d := HomogeneousQuotientComparison.desc p (u ≫ q) h
  have hd : p ≫ d = u ≫ q := HomogeneousQuotientComparison.fac_desc p _ h
  refine ⟨d, ?_⟩
  let V : Over S := Over.mk (pullback.fst i.left p.left ≫ W.hom)
  let a : V ⟶ W := Over.homMk (pullback.fst i.left p.left) rfl
  let b : V ⟶ U := Over.homMk (pullback.snd i.left p.left) (by
    rw [← Over.w p, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w i]
    rfl)
  have hab : a ≫ i = b ≫ p := Over.OverMorphism.ext pullback.condition
  have : Epi a.left := by
    change Epi (pullback.fst i.left p.left)
    infer_instance
  have : Epi a := Over.epi_of_epi_left a
  apply (cancel_epi a).mp
  rw [← Category.assoc a i, hab, Category.assoc, hd, ← Category.assoc, ← Category.assoc]
  apply hf
  rw [Category.assoc, hx, Category.assoc, hu, ← Category.assoc, hab, Category.assoc]

private theorem values_of_projection {R : CommRingCat.{u}} {G : GroupScheme (Spec R)}
    [IsAffine G.X.left] {M : Type u} [AddCommGroup M]
    (j : (Diagonalizable.groupScheme R M).toGrp ⟶ G)
    {A : CommAlgCat.{u} R} (B : Subalgebra R A)
    (x : (algSpec R).obj (op A) ⟶ G.X)
    (d : (algSpec R).obj (op (CommAlgCat.of R B)) ⟶ quotientScheme (ofTranslation j))
    (hd : x ≫ translationProjection j = (algSpec R).map (CommAlgCat.ofHom B.val).op ≫ d) :
    ∀ w ∈ degreeZero (c := (coaction (ofTranslation j)).hom.toRingHom),
      ((AffineCoordinates.pointEquiv G A).symm x).hom w ∈ B := by
  let f := (AffineCoordinates.pointEquiv G A).symm x
  let g := (algSpec.fullyFaithful.preimage d).unop
  have he : invariantInclusion (ofTranslation j) ≫ f = g ≫ CommAlgCat.ofHom B.val := by
    apply Quiver.Hom.op_inj
    apply (algSpec R).map_injective
    rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp]
    unfold f g AffineCoordinates.pointEquiv
    simp only [Equiv.coe_fn_symm_mk, Quiver.Hom.op_unop, algSpec.fullyFaithful.map_preimage,
      Category.assoc]
    exact hd
  intro w hw
  let z : invariantAlgebra (ofTranslation j) := ⟨w, hw⟩
  change (invariantInclusion (ofTranslation j) ≫ f).hom z ∈ B
  rw [he]
  exact (g.hom z).property

/-- The projection to the invariant spectrum descends along the local lift. -/
theorem invariantBound : InvariantBoundStatement.{u} := by
  intro R G _ M _ j hj Z r hr A B x z hx hu
  obtain ⟨U, p, u, _, _, _, hu⟩ := hu
  have hf (V : Over (Spec R)) (g h : V ⟶ G.X) (he : g ≫ r = h ≫ r) :
      g ≫ translationProjection j = h ≫ translationProjection j :=
    (translationProjection_left_fibers j hj V g h).mpr (hr V g h he)
  obtain ⟨d, hd⟩ := descend_projection _ r hf _ x z hx p u hu
  exact values_of_projection j B x d hd

end Langlands.GroupScheme.CharacterAction
