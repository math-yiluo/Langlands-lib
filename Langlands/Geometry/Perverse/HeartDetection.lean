import Langlands.Geometry.Perverse.AffineRealization
import Langlands.Geometry.Perverse.AffineTestReduction
import Langlands.Geometry.Perverse.ClosedImageProof

/-! # The affine criterion on the heart and reduction to relative lines -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Langlands.Henniart.Laumon AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [local instance 30000] adicDerived

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- The compact support criterion for upper weights on all realized perverse sheaves. -/
def DetectsHeart (ι : PadicAlgCl ℓ →+* ℂ) {k : Type u} [Field k] [Fintype k]
    [Fact (ringChar k ≠ ℓ)] (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] : Prop :=
  ∀ A : Heart ℓ X.left,
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
    letI : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
    letI : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
    DetectsUpper ι ((weilRealization k ℓ X).obj A.obj)

/-- Passage from the criterion on a base and its finite scalar extensions
to the criterion on a relative affine line. All schemes are viewed over `k`. -/
def LineStep (ι : PadicAlgCl ℓ →+* ℂ) (k : Type u) [Field k] [Fintype k]
    [Fact (ringChar k ≠ ℓ)] : Prop :=
  ∀ (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom], DetectsHeart ι X →
    (∀ (L : Type u) [Field L] [Finite L] [Algebra k L] [Module.Finite k L]
      (X' : Over (Spec (.of k))) [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom]
      [IsSeparated X'.hom] (a : X'.left ⟶ X.left) (c : X'.left ⟶ specOver L),
      a ≫ X.hom = X'.hom → IsPullback a c X.hom (specOver L ↘ Spec (.of k)) →
      DetectsHeart ι X') →
    ∀ (Y : Over (Spec (.of k))) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
      [IsSeparated Y.hom] (p : Y.left ⟶ X.left) (q : Y.left ⟶ affineLine k),
      p ≫ X.hom = Y.hom → IsPullback p q X.hom (affineLine k ↘ Spec (.of k)) →
      DetectsHeart ι Y

variable {k : Type u} [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)]
    {ι : PadicAlgCl ℓ →+* ℂ}

section
variable {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

set_option maxHeartbeats 1200000 in
lemma detectsHeartFinite [IsFinite X.hom] : DetectsHeart ι X := by
  let : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  have : IsFinite (X.left ↘ Spec (.of k)) := ‹IsFinite X.hom›
  have : IsAffine X.left := isAffine_of_isAffineHom X.hom
  intro A
  apply detectsUpperOfFinite
  intro n hn
  rcases lt_or_gt_of_ne hn with hn | hn
  · exact (affineRealized ℓ X A.obj A.property 1 n (by decide) hn).2
  · have h := (affineRealized ℓ X A.obj A.property n (-1) hn (by decide)).1
    exact h.of_iso ((WeilComplex.homologySheaf n).mapIso
      (WeilComplex.derivedLowerShriekObjIsoDerivedLowerStar (X.left ↘ Spec (.of k))
        ((weilRealization k ℓ X).obj A.obj)))

set_option maxHeartbeats 1200000 in
lemma detectsHeartOfClosed (f : X ⟶ Y) [IsClosedImmersion f.left] (h : DetectsHeart ι Y) :
    DetectsHeart ι X := by
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  have : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  have : LocallyOfFiniteType (Y.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType Y.hom›
  have : QuasiCompact (Y.left ↘ Spec (.of k)) := ‹QuasiCompact Y.hom›
  have : IsSeparated (Y.left ↘ Spec (.of k)) := ‹IsSeparated Y.hom›
  obtain ⟨r, _, b, _⟩ := closedImage k ℓ Fact.out Y.left X.left Y.hom f.left
  intro A
  let B : Heart ℓ Y.left := ⟨(push ℓ f.left r).obj A.obj,
    (b A.obj 0).1.mpr A.property.1, (b A.obj 0).2.mpr A.property.2⟩
  apply detectsUpperOfFinitePush f.left
  exact DetectsUpper.of_iso ((realizationPushIso f r).app A.obj ≪≫
    (WeilComplex.derivedLowerShriekObjIsoDerivedLowerStar f.left
      ((weilRealization k ℓ X).obj A.obj)).symm) (h B)

set_option maxHeartbeats 1200000 in
lemma detectsHeartOfAffine (h : ∀ (Y : Over (Spec (.of k))) [LocallyOfFiniteType Y.hom]
    [QuasiCompact Y.hom] [IsSeparated Y.hom] [IsAffine Y.left], DetectsHeart ι Y) :
    DetectsHeart ι X := by
  let : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  have : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  intro A
  apply detectsUpperOfAffineOpens
  intro U _ _ _ _ _ j _ _
  let Y := Over.mk (U ↘ Spec (.of k))
  have : LocallyOfFiniteType Y.hom := ‹LocallyOfFiniteType (U ↘ Spec (.of k))›
  have : QuasiCompact Y.hom := ‹QuasiCompact (U ↘ Spec (.of k))›
  have : IsSeparated Y.hom := ‹IsSeparated (U ↘ Spec (.of k))›
  have : IsAffine Y.left := ‹IsAffine U›
  let f : Y ⟶ X := Over.homMk j (comp_over j (Spec (.of k)))
  have : Etale f.left := inferInstanceAs (Etale j)
  let B : Heart ℓ Y.left := ⟨(pull ℓ f.left).obj A.obj, heart_pull_etale ℓ f A⟩
  exact DetectsUpper.of_iso ((weilRealizationUpperStarIso ℓ f).app A.obj) (h Y B)

end
end Langlands.Geometry.Perverse.WeightAmplification
