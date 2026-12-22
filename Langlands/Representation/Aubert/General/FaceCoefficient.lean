import Langlands.Representation.Aubert.General.FaceInduction
import Langlands.Representation.Aubert.General.NormalizedFrobeniusAdjunction

/-! # Coefficients of normalized induction and restriction on a conjugated face -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
open CategoryTheory
universe uG uV

namespace Langlands.Aubert.General.FaceStage
open Jacquet.Localization FrobeniusAdjunction
variable {G B : Type uG} [Group G] [Group B] [TopologicalSpace G] [TopologicalSpace B]
  [LocallyCompactSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace B] [NonarchimedeanGroup B]
  {Q M N : Subgroup G} (h : IsSemidirectDecomposition Q M N) (hc : IsClosed (N : Set G))
  (b : B ≃ₜ* M) (n : G) {R L V : Subgroup B} {T D W : Subgroup G}
  (hR : IsSemidirectDecomposition R L V) (hcR : IsClosed (V : Set B))
  (hT : IsSemidirectDecomposition T D W) (hcT : IsClosed (W : Set G))
  (ht : IsProduct N b n R T) (hV : IsLimitOfCompactSubgroups V) (hw : IsProduct N b n V W)
  (hδ : IsUnimodularModulus N hc) (hδR : IsUnimodularModulus V hcR)
  (hδT : IsUnimodularModulus W hcT) (A : SmoothRep.{0,uG,max uG uV} ℂ G)

/-- The coefficient on a parabolic obtained by restriction and reinflation. -/
abbrev coeff := inducingRepresentation h hc ((jacquetFunctor h hc).obj A)

include hδ in
theorem coeff_mk (p : Q) (a : A) :
    coeff h hc A p (mk A.representation N 1 a) =
      mk A.representation N 1 (A.representation p a) :=
  (FrobeniusAdjunction.jacquetMk_parabolic.{uG,uV} h hc hδ A p a).symm

local notation "X" => Functor.obj (coarseJacquet h hc b) A

/-- The coefficient on the fine parabolic arising from induction in stages. -/
abbrev stagedCoeff :=
  (innerCoeff h hc b R (coeff hR hcR (X))).comp (fineProject h b n R T ht)

include hδ in
omit [LocallyCompactSpace B] [NonarchimedeanGroup B] in
private theorem coarse_mk (p : Q) (a : A) :
    ((half h hc b).toMonoidHom (project h b p) : ℂ) •
        (X).representation (project h b p) (mk A.representation N 1 a) =
      mk A.representation N 1 (A.representation p a) := by
  change (HaarModulus.closedHalfCharacter N hc M h.levi_le_normalizer (b (project h b p)) : ℂ) •
    ((jacquetFunctor h hc).obj A).representation (b (project h b p)) (mk A.representation N 1 a) = _
  have he : b (project h b p) = h.projection p := b.apply_symm_apply _
  rw [he, FrobeniusAdjunction.jacquetMk_parabolic.{uG,uV} h hc hδ A, closedHalfCharacter_eq_comp_projection h hc hδ]
  rfl

include hδ hδR in
theorem stagedCoeff_doubleClass (t : T) (a : A) :
    stagedCoeff h hc b n hR hcR ht A t (doubleClass h hc b V A a) =
      doubleClass h hc b V A (A.representation (n * (t : G) * n⁻¹) a) := by
  let p : Q := ⟨(conjugateEquiv n T t : G), conjugate_le h b n R T ht (conjugateEquiv n T t).property⟩
  let r := fineProject h b n R T ht t
  change ((half h hc b).toMonoidHom (project h b p) : ℂ) •
      coeff hR hcR (X) r (mk (X).representation V 1 (mk A.representation N 1 a)) =
    mk (X).representation V 1 (mk A.representation N 1 (A.representation p a))
  erw [coeff_mk.{uG,uV} hR hcR hδR, ← coarse_mk.{uG,uV} h hc b hδ, map_smul]
  rfl

/-- Collapse of successive coinvariants identifies the two normalized coefficients
as representations of the fine parabolic. -/
def coefficientEquiv : Representation.Equiv (stagedCoeff h hc b n hR hcR ht A) (coeff hT hcT A) where
  toLinearEquiv := collapseEquiv h hc b n V W hV hw A
  isIntertwining' t := by
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := doubleClass_surjective h hc b V A x
    change collapse h hc b n V W hV hw A
      (stagedCoeff h hc b n hR hcR ht A t (doubleClass h hc b V A a)) =
      coeff hT hcT A t (collapse h hc b n V W hV hw A (doubleClass h hc b V A a))
    erw [stagedCoeff_doubleClass.{uG,uV} h hc b n hR hcR ht hδ hδR, collapse_doubleClass h hc b n V W hV hw A,
      collapse_doubleClass h hc b n V W hV hw A, coeff_mk.{uG,uV} hT hcT hδT,
      ← Module.End.mul_apply, ← map_mul, ← mul_assoc, inv_mul_cancel_left, map_mul,
      Module.End.mul_apply]

end Langlands.Aubert.General.FaceStage
