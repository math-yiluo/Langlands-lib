import Langlands.Covering.BrylinskiDeligne.SteinbergRankOneCentralityStatement
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.End

/-!
# The rank-one conjugation and centrality argument

From root additivity (A) and the rank-one relation (B′) alone, conjugation by the torus word
`h_α(a)` scales the parameter of `x_α` by `a²` and that of `x_{−α}` by `a⁻²`
(Steinberg, *Lectures on Chevalley Groups*, AMS 2016, Chapter 6, Lemma 37(a),(d), printed
p. 44). Hence each torus defect `h_α(a) h_α(b) h_α(ab)⁻¹` commutes with every root generator
when the root indices are exactly `α` and `−α`, and the normal closure of the defects, which is
the kernel of the projection onto the torus-defect quotient, is central. This proves
`SteinbergRankOneCentralityStatement`.
-/

namespace Langlands.Covering.BrylinskiDeligne.SteinbergPresentationData

variable {F ι G : Type*} [Field F] [Group G] (D : SteinbergPresentationData ι)

/-- Root additivity implies that negating the parameter inverts the Weyl word. -/
theorem weylWord_neg_of_additive (x : ι → F → G)
    (hadd : ∀ α t u, x α t * x α u = x α (t + u)) (α : ι) (a : Fˣ) :
    D.weylWord x α (-a) = (D.weylWord x α a)⁻¹ := by
  have hneg (β : ι) (t : F) : x β (-t) = (x β t)⁻¹ := by
    have hzero : x β 0 = 1 := by
      apply mul_left_cancel (a := x β 0)
      simpa only [zero_add, mul_one] using hadd β 0 0
    apply eq_inv_of_mul_eq_one_right
    rw [hadd, add_neg_cancel, hzero]
  simp [weylWord, hneg, mul_inv_rev, mul_assoc]

end Langlands.Covering.BrylinskiDeligne.SteinbergPresentationData

namespace Langlands.Covering.BrylinskiDeligne.SteinbergGroup

variable {F ι : Type*} [Field F] (D : SteinbergPresentationData ι)

/-- Negating the parameter inverts the Weyl word by root additivity. -/
theorem weylWord_neg (α : ι) (a : Fˣ) :
    weylWord D α (-a) = (weylWord D α a)⁻¹ :=
  D.weylWord_neg_of_additive _ (rootGenerator_satisfiesSteinbergRelations D).1 α a

variable (hRank : D.rank = .one)

include hRank

/-- The rank-one relation (B′), expressed by the inner automorphism of the Weyl word. -/
theorem conj_weylWord_rootGenerator (α : ι) (a : Fˣ) (t : F) :
    MulAut.conj (weylWord D α a) (rootGenerator D α t) =
      rootGenerator D (D.opposite α) (-((a : F) ^ 2)⁻¹ * t) := by
  have hw := (rootGenerator_satisfiesSteinbergRelations (F := F) D).2
  rw [hRank] at hw
  simpa only [MulAut.conj_apply, weylWord_neg, zpow_neg, zpow_ofNat] using hw α a t

/-- The inverse of (B′) gives the action of the Weyl word on the opposite root. -/
theorem conj_weylWord_opposite_rootGenerator (α : ι) (a : Fˣ) (t : F) :
    MulAut.conj (weylWord D α a) (rootGenerator D (D.opposite α) t) =
      rootGenerator D α (-((a : F) ^ 2) * t) := by
  have hscalar : -(((-a : Fˣ) : F) ^ 2)⁻¹ * (-((a : F) ^ 2) * t) = t := by
    rw [Units.val_neg, neg_sq, ← mul_assoc, neg_mul_neg,
      inv_mul_cancel₀ (pow_ne_zero 2 a.ne_zero), one_mul]
  have he := conj_weylWord_rootGenerator D hRank α (-a) (-((a : F) ^ 2) * t)
  rw [hscalar] at he
  calc
    _ = (MulAut.conj (weylWord D α a) * MulAut.conj (weylWord D α (-a)))
          (rootGenerator D α (-((a : F) ^ 2) * t)) := by rw [MulAut.mul_apply, he]
    _ = _ := by rw [← map_mul, weylWord_neg, mul_inv_cancel, map_one, MulAut.one_apply]

/-- The torus word scales the root parameter by the square of its parameter. -/
theorem conj_torusWord_rootGenerator (α : ι) (a : Fˣ) (t : F) :
    MulAut.conj (torusWord D α a) (rootGenerator D α t) =
      rootGenerator D α ((a : F) ^ 2 * t) := by
  change MulAut.conj (weylWord D α a * weylWord D α (-1)) (rootGenerator D α t) = _
  rw [map_mul, MulAut.mul_apply,
    conj_weylWord_rootGenerator D hRank, conj_weylWord_opposite_rootGenerator D hRank]
  simp [neg_sq]

/-- The torus word scales the opposite-root parameter by the inverse square. -/
theorem conj_torusWord_opposite_rootGenerator (α : ι) (a : Fˣ) (t : F) :
    MulAut.conj (torusWord D α a) (rootGenerator D (D.opposite α) t) =
      rootGenerator D (D.opposite α) (((a : F) ^ 2)⁻¹ * t) := by
  change MulAut.conj (weylWord D α a * weylWord D α (-1))
    (rootGenerator D (D.opposite α) t) = _
  rw [map_mul, MulAut.mul_apply,
    conj_weylWord_opposite_rootGenerator D hRank, conj_weylWord_rootGenerator D hRank]
  simp [neg_sq]

end Langlands.Covering.BrylinskiDeligne.SteinbergGroup

namespace Langlands.Covering.BrylinskiDeligne

universe u v

/-- The torus defects are central, hence so is their normal closure. -/
theorem steinbergRankOneCentrality : SteinbergRankOneCentralityStatement.{u, v} := by
  intro F _ ι D hRank hRoots
  obtain ⟨γ, -, hPair⟩ := hRoots
  have hRoot (α β : ι) : β = α ∨ β = D.opposite α := by
    rcases hPair α with rfl | rfl
    · exact hPair β
    · simpa only [D.opposite_involutive γ, or_comm] using hPair β
  rw [SteinbergGroup.ker_toTorusDefectQuotient]
  apply Subgroup.normalClosure_le_normal
  simp only [Set.iUnion_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
  intro α a b
  have hAction :
      MulAut.conj (SteinbergGroup.torusWord D α a * SteinbergGroup.torusWord D α b) =
        MulAut.conj (SteinbergGroup.torusWord D α (a * b)) := by
    apply MulEquiv.toMonoidHom_injective
    apply SteinbergGroup.hom_ext D
    intro β t
    change MulAut.conj (SteinbergGroup.torusWord D α a * SteinbergGroup.torusWord D α b)
        (SteinbergGroup.rootGenerator D β t) =
      MulAut.conj (SteinbergGroup.torusWord D α (a * b))
        (SteinbergGroup.rootGenerator D β t)
    rcases hRoot α β with rfl | rfl
    · simp only [map_mul, MulAut.mul_apply, SteinbergGroup.conj_torusWord_rootGenerator D hRank,
        Units.val_mul, mul_pow, mul_assoc]
    · simp only [map_mul, MulAut.mul_apply,
        SteinbergGroup.conj_torusWord_opposite_rootGenerator D hRank, Units.val_mul, mul_pow,
        mul_inv_rev, mul_comm ((a : F) ^ 2)⁻¹, mul_assoc]
  have hDefect : MulAut.conj (SteinbergGroup.torusDefect D α a b) = 1 := by
    simp only [SteinbergPresentationData.torusDefectWord, map_mul, map_inv]
    rw [← map_mul, hAction, mul_inv_cancel]
  rw [Subgroup.mem_center_iff]
  intro g
  have he := DFunLike.congr_fun hDefect g
  rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at he
  exact he.symm

end Langlands.Covering.BrylinskiDeligne
