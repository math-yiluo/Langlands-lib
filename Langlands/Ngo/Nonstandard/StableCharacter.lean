import Langlands.Ngo.Nonstandard.FineExtension
import Langlands.Ngo.Support.StableSupportMeeting
import Langlands.Geometry.Perverse.GeometricTruncationProof
import Mathlib.CategoryTheory.Conj

/-! # The arithmetic stable part as a geometric trivial-character piece -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

universe u v
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

variable {ℓ : ℕ} [Fact ℓ.Prime]

private lemma unit_scalar {K : Type u} [Field K] [IsSepClosed K] [Fact (ringChar K).Prime]
    [Fact (ringChar K ≠ ℓ)] (S : Over (Spec (.of K))) [LocallyOfFiniteType S.hom]
    [QuasiCompact S.hom] [IsSeparated S.hom] (A : Db ℓ S.left) :
    supportScalar ℓ S A 1 = 𝟙 A := by
  have h : fiberScalar ℓ S 1 = 𝟙 _ := by
    unfold fiberScalar
    dsimp only
    rw [map_one, End.one_asHom, CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id]
  rw [supportScalar, h, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]

variable {k : Type u} [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

local instance : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩

namespace PerverseAction
attribute [local instance] PerverseAction.group PerverseAction.finite

variable (D : PerverseAction.{u,v} ℓ X)

/-- Geometric direct image underlying the arithmetic total complex. -/
def geometricTotal : Db ℓ (geometricFiberOver X).left :=
  (pull ℓ X.hom.geometricFiberProj).obj D.total

/-- Geometric pullback of an arithmetic perverse sheaf in the heart. -/
def geometricGrade (B : Heart ℓ X.left) : Heart ℓ (geometricFiberOver X).left :=
  (restrictHeart ℓ X.hom.geometricFiberProj (geometric_preservesHeart X)).obj B

/-- The comparison of perverse cohomology with geometric pullback in degree `i`. -/
def gradeIso (h : HasMiddleCut ℓ (geometricFiberOver X).left 0) (i : ℤ) :
    (stablePull ℓ X).obj (perverseGrading X.hom D.total i) ≅
      ((perverseCohomology ℓ (geometricFiberOver X).left h i).obj D.geometricTotal).obj :=
  (Classical.choice (geometricTruncation k ℓ X i).2.2).app D.total

/-- Action in the geometric perverse heart obtained by conjugating with `gradeIso`. -/
def geometricAction (h : HasMiddleCut ℓ (geometricFiberOver X).left 0) (i : ℤ) :
    D.Γ →* End ((perverseCohomology ℓ (geometricFiberOver X).left h i).obj D.geometricTotal) :=
  let T := (perverseCohomology ℓ (geometricFiberOver X).left h i).obj D.geometricTotal
  let e := (heart ℓ (geometricFiberOver X).left).fullyFaithfulι.mulEquivEnd T
  e.symm.toMonoidHom.comp ((D.gradeIso h i).conj.toMonoidHom.comp (D.action i))

variable {D} {B : ℤ → Heart ℓ X.left}

/-- Pullback of any arithmetic stable realization is the largest trivial-character
piece of the geometric perverse cohomology. -/
theorem Stable.characterPiece (hB : D.Stable B)
    (h : HasMiddleCut ℓ (geometricFiberOver X).left 0) (i : ℤ) :
    IsCharacterPiece ℓ (geometricFiberOver X) 1
      (perverseCohomology ℓ (geometricFiberOver X).left h i) D.geometricTotal
      (D.geometricAction h i) (geometricGrade (X := X) (B i)) := by
  obtain ⟨r, hr⟩ := hB i
  let F := stablePull ℓ X
  let e := D.gradeIso h i
  have hf (g : D.Γ) : F.map r.i ≫ (D.action i g).asHom = F.map r.i := by
    have hi := hr.1 g
    have hmap : F.map r.i ≫ F.map (r.r ≫ r.i) = F.map r.i := by
      rw [← F.map_comp, r.retract_assoc]
    calc
      _ = F.map r.i ≫ F.map (r.r ≫ r.i) ≫ (D.action i g).asHom := by rw [← Category.assoc, hmap]
      _ = _ := by rw [hi, hmap]
  have hg (g : D.Γ) : (D.geometricAction h i g).asHom.hom =
      e.inv ≫ (D.action i g).asHom ≫ e.hom := rfl
  refine ⟨⟨⟨F.map r.i ≫ e.hom⟩, ⟨e.inv ≫ F.map r.r⟩, ?_⟩, ?_, ?_⟩
  · apply (heart ℓ (geometricFiberOver X).left).ι.map_injective
    change (F.map r.i ≫ e.hom) ≫ e.inv ≫ F.map r.r = 𝟙 (F.obj (B i))
    rw [Category.assoc, e.hom_inv_id_assoc, ← F.map_comp, r.retract, F.map_id]
  · intro g
    simp only [MonoidHom.one_apply, Units.val_one, unit_scalar, CategoryTheory.Functor.map_id,
      Category.comp_id]
    apply (heart ℓ (geometricFiberOver X).left).ι.map_injective
    change (F.map r.i ≫ e.hom) ≫ (D.geometricAction h i g).asHom.hom = F.map r.i ≫ e.hom
    rw [hg, Category.assoc, e.hom_inv_id_assoc, ← Category.assoc, hf]
  · intro T j hj
    simp only [MonoidHom.one_apply, Units.val_one, unit_scalar, CategoryTheory.Functor.map_id,
      Category.comp_id] at hj
    have hfix (g : D.Γ) : (j.hom ≫ e.inv) ≫ (D.action i g).asHom = j.hom ≫ e.inv := by
      apply (cancel_mono e.hom).mp
      rw [Category.assoc, Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id, ← hg]
      exact congrArg (fun u => u.hom) (hj g)
    have he := hr.2 T.obj (j.hom ≫ e.inv) hfix
    refine ⟨⟨(j.hom ≫ e.inv) ≫ F.map r.r⟩, ?_⟩
    apply (heart ℓ (geometricFiberOver X).left).ι.map_injective
    change ((j.hom ≫ e.inv) ≫ F.map r.r) ≫ F.map r.i ≫ e.hom = j.hom
    rw [← Category.assoc, Category.assoc (j.hom ≫ e.inv), ← F.map_comp, he,
      Category.assoc, e.inv_hom_id, Category.comp_id]

end PerverseAction
end Langlands.Ngo.Nonstandard
