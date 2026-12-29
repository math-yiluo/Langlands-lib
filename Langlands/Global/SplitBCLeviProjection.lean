import Langlands.GroupScheme.FormIsometryLeviProjection
import Langlands.Global.ClassicalMatrixModel

/-! # The Levi projection of the standard parabolic subgroup schemes of `Sp_{2n}` and `SO_{2n+1}`

The classical interpretation is over fields of characteristic zero. Over arbitrary fields
the arguments concern the bilinear isometry scheme with the indicated determinant cut
and its intersections with the ambient block subgroups.

The weights `cutWeight b n c = -SplitBC.cutLabel b c` of a standard parabolic of `splitBC K b n`
are compatible with the antidiagonal Gram matrix: the label of the reversed index is the negative
label, so the weights of two paired coordinates add up to zero and the weights sum to zero. The
standard parabolic subgroup scheme is therefore the dynamic parabolic of the diagonal cocharacter
of these weights, and the limit at zero gives the Levi projection onto the standard Levi subgroup
scheme, a retraction of its inclusion.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Global.ClassicalMatrixModel

open _root_.Langlands.GroupScheme _root_.Langlands.Endoscopy

variable (K : Type u) [Field K] (b : SplitBC.Family) (n : ℕ)

/-- The weights of a standard parabolic are compatible with the Gram matrix of `splitBC K b n`. -/
theorem isFormWeight_cutWeight (c : EvenOrthogonal.Cuts n) :
    FormIsometry.IsFormWeight (R := CommRingCat.of K) (SplitBC.gram b n K) (b = .oddSO)
      (cutWeight b n c) := by
  refine ⟨fun i j hij => ?_, fun _ => ?_⟩
  · have hj : j = i.rev := by
      by_contra h
      apply hij
      simp [SplitBC.gram, h]
    subst hj
    simp only [cutWeight]
    rw [SplitBC.cutLabel_isSelfDual c i]
    ring
  · have h := Equiv.sum_comp Fin.revPerm (cutWeight b n c)
    simp only [Fin.revPerm_apply, cutWeight, Finset.sum_neg_distrib] at h
    have h2 : ∑ x : SplitBC.Index b n, SplitBC.cutLabel b c x.rev =
        -∑ x : SplitBC.Index b n, SplitBC.cutLabel b c x := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => SplitBC.cutLabel_isSelfDual c x
    simp only [cutWeight, Finset.sum_neg_distrib, neg_eq_zero]
    linarith

/-- The Levi projection of the standard parabolic subgroup scheme of the cuts `c` onto its
standard Levi subgroup scheme. -/
def standardLeviProjection (c : EvenOrthogonal.Cuts n) :
    standardParabolic K b n c ⟶ standardLevi K b n c :=
  FormIsometry.leviProjection (isFormWeight_cutWeight K b n c)

/-- The Levi projection restricts to the identity on the standard Levi subgroup scheme. -/
theorem standardLeviHom_comp_standardLeviProjection (c : EvenOrthogonal.Cuts n) :
    standardLeviHom K b n c ≫ standardLeviProjection K b n c = 𝟙 _ :=
  FormIsometry.leviHom_comp_leviProjection _

end Langlands.Global.ClassicalMatrixModel
