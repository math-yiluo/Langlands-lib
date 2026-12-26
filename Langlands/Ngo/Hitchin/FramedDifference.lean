import Langlands.Ngo.Hitchin.Picard
import Langlands.GroupScheme.TorsorInverse

/-! # Evaluation and uniqueness of framed isomorphisms -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.FramedTorsor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {Y : Scheme.{u}} {H : GroupScheme Y} {Z : Over Y}

/-- Evaluate a section of the group on the framing scheme. -/
def evaluate (H : GroupScheme Y) (Z : Over Y) : (Over.mk (𝟙 Y) ⟶ H.X) →* (Z ⟶ H.X) where
  toFun s := Over.homMk Z.hom (Category.comp_id _) ≫ s
  map_one' := by rw [MonObj.comp_one]
  map_mul' a b := by rw [MonObj.comp_mul]

variable [IsCommMonObj H.X] {P Q : FppfTorsor H} (f g : P ⟶ Q)

private lemma descend :
    ∃ s : Over.mk (𝟙 Y) ⟶ H.X, evaluate H P.X s = Q.difference f.iso.hom g.iso.hom := by
  obtain ⟨a, ha, h⟩ := exists_section_of_forall_eq (Q.difference f.iso.hom g.iso.hom) (by
    intro T x y
    obtain ⟨b, rfl, _⟩ := P.simplyTransitive x y
    rw [Q.comp_difference, Q.comp_difference, f.equivariant, g.equivariant]
    symm
    apply Q.difference_eq
    rw [← mul_smul, mul_comm, mul_smul, Q.difference_smul])
  exact ⟨Over.homMk a h, Over.OverMorphism.ext ha⟩

/-- The unique section translating one unframed isomorphism to the other. -/
def homDifference : Over.mk (𝟙 Y) ⟶ H.X := (descend f g).choose

lemma homDifference_apply {T : Over Y} (x : T ⟶ P.X) :
    evaluate H T (homDifference f g) = Q.difference (x ≫ f.iso.hom) (x ≫ g.iso.hom) := by
  rw [← Q.comp_difference, ← (descend f g).choose_spec]
  change _ = x ≫ Over.homMk P.X.hom (Category.comp_id _) ≫ homDifference f g
  rw [← Category.assoc]
  exact congrArg (· ≫ homDifference f g) (Over.OverMorphism.ext (Over.w x).symm)

lemma homDifference_eq_one_iff : homDifference f g = 1 ↔ f = g := by
  constructor
  · intro h
    have he := (descend f g).choose_spec
    change evaluate H P.X (homDifference f g) = _ at he
    rw [h, map_one] at he
    apply FppfTorsor.Hom.ext
    apply Iso.ext
    simpa only [← he, one_smul] using Q.difference_smul f.iso.hom g.iso.hom
  · rintro rfl
    apply Over.OverMorphism.ext
    apply (cancel_epi P.X.hom).mp
    have he : evaluate H P.X (homDifference f f) = 1 :=
      (descend f f).choose_spec.trans (Q.difference_eq (one_smul _ _))
    exact congrArg Over.Hom.left (he.trans (map_one (evaluate H P.X)).symm)

/-- Preservation of the frame kills the difference at the mark. -/
lemma evaluate_difference {R S : FramedTorsor H Z} (a b : R ⟶ S) :
    evaluate H Z (homDifference a.torsorMap b.torsorMap) = 1 := by
  rw [homDifference_apply _ _ R.frame, a.comm, b.comm]
  exact S.torsor.difference_eq (one_smul _ _)

theorem subsingleton_of_injective (h : Function.Injective (evaluate H Z))
    (R S : FramedTorsor H Z) : Subsingleton (R ⟶ S) := by
  constructor
  intro a b
  apply Hom.ext
  exact (homDifference_eq_one_iff _ _).mp (h ((evaluate_difference a b).trans
    (map_one (evaluate H Z)).symm))

variable [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]

private lemma trivial_frame (s : Over.mk (𝟙 Y) ⟶ H.X) :
    (1 : Z ⟶ H.X) ≫ ((FppfTorsor.trivial H).ofSection s).iso.hom = evaluate H Z s := by
  rw [FppfTorsor.comp_ofSection, one_smul]
  exact congrArg (· ≫ s) (toUnit_unique _ _)

/-- Thinness on all framed torsors is equivalent to injectivity on sections.
The converse only needs the trivial torsor with varying frames. -/
theorem thin_iff :
    (∀ R S : FramedTorsor H Z, Subsingleton (R ⟶ S)) ↔ Function.Injective (evaluate H Z) := by
  refine ⟨?_, subsingleton_of_injective⟩
  intro h s t e
  let U := FppfTorsor.trivial H
  let R : FramedTorsor H Z := ⟨U, 1⟩
  let S : FramedTorsor H Z := ⟨U, evaluate H Z t⟩
  let a : R ⟶ S := ⟨U.ofSection s, (trivial_frame s).trans e⟩
  let b : R ⟶ S := ⟨U.ofSection t, trivial_frame t⟩
  exact U.trivializationEquiv.symm.injective (congrArg Hom.torsorMap ((h R S).elim a b))

end Langlands.Ngo.Hitchin.FramedTorsor
