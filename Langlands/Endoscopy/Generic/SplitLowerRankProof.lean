import Langlands.Endoscopy.Generic.SplitLowerRank
import Langlands.Endoscopy.Generic.SkewRankProof
import Langlands.Endoscopy.Tempered.SplitOrbitPatchProof

/-! # The nilpotence exponent and the commutator rank -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open SplitBC Module
open scoped _root_.Matrix
namespace SplitLowerRank

theorem large_kernel {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (f : Module.End F V) (k : ℕ) (hk : k < finrank F V) (h : f ^ k = 0) :
    1 < finrank F (LinearMap.ker f) := by
  by_contra! hsmall
  have bound (r : ℕ) : finrank F V ≤ finrank F (LinearMap.range (f ^ r)) + r := by
    induction r with
    | zero => rw [pow_zero, Module.End.one_eq_id, LinearMap.range_id, finrank_top, add_zero]
    | succ r ih =>
      let R := LinearMap.range (f ^ r)
      have hker : finrank F (LinearMap.ker (f.domRestrict R)) ≤ 1 := by
        rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq R]
        exact (Submodule.finrank_mono (Submodule.map_comap_le _ _)).trans hsmall
      have hd := (f.domRestrict R).finrank_range_add_finrank_ker
      rw [LinearMap.range_domRestrict] at hd
      have hr : LinearMap.range (f ^ (r + 1)) = R.map f := by
        rw [pow_succ', Module.End.mul_eq_comp, LinearMap.range_comp]
      rw [hr]
      change finrank F V ≤ finrank F R + r at ih
      omega
  have he := bound k
  rw [h, LinearMap.range_zero, finrank_bot] at he
  omega

private theorem symm (F : Type) [Field F] (b : Family) (n : ℕ) :
    match b with
    | .oddSO => (gram .oddSO n F)ᵀ = gram .oddSO n F
    | .sp => (gram .sp n F)ᵀ = -gram .sp n F := by
  cases b with
  | oddSO =>
    ext i j
    have h : i = j.rev ↔ j = i.rev := Fin.rev_eq_iff.symm.trans eq_comm
    simp [gram, h]
  | sp =>
    ext i j
    by_cases h : j = i.rev
    · subst j
      have hi : n ≤ i.rev.val ↔ ¬ n ≤ i.val := by
        have hlt : i.val < 2 * n := i.isLt
        change n ≤ 2 * n - (i.val + 1) ↔ ¬ n ≤ i.val
        omega
      simp only [Matrix.transpose_apply, gram, Matrix.of_apply, Fin.rev_rev, ite_true,
        Matrix.neg_apply, true_and, hi]
      split <;> simp_all
    · have h' : i ≠ j.rev := fun he => h (Fin.rev_eq_iff.mpr he).symm
      simp [gram, h, h']

end SplitLowerRank

/-- A nilpotence index strictly below the defining dimension forces a larger
centralizer and hence a smaller commutator rank. -/
theorem splitLowerRank : SplitLowerRankStatement := by
  intro F _ _ b n x hpos hx
  have hk : size b n - 1 < finrank F (Index b n → F) := by
    rw [Module.finrank_pi, Fintype.card_fin]
    omega
  have hpow : x.val.mulVecLin ^ (size b n - 1) = 0 := by
    change (Matrix.toLinAlgEquiv' x.val) ^ (size b n - 1) = 0
    rw [← map_pow,hx,map_zero]
  have hker := SplitLowerRank.large_kernel _ _ hk hpow
  have hb : IsUnit (gram b n F) := by
    rw [← coe_gramUnit]
    exact (gramUnit b n F).isUnit
  have hs : (gram b n F)ᵀ = gram b n F ∨ (gram b n F)ᵀ = -gram b n F := by
    cases b with
    | sp => exact Or.inr (SplitLowerRank.symm F .sp n)
    | oddSO => exact Or.inl (SplitLowerRank.symm F .oddSO n)
  let A := (LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp (lieSpace b n F).subtype
  have hc : n < finrank F (LinearMap.ker A) := by
    obtain ⟨hle,hlt⟩ := skewRank (gram b n F) (lieSpace b n F) hb hs (fun _ => Iff.rfl) x
      ⟨_,hx⟩ hker
    unfold A
    cases b with
    | sp =>
      specialize hlt (SplitLowerRank.symm F .sp n)
      rw [Fintype.card_fin] at hlt
      exact (show ∀ k : ℕ, 2 * n < 2 * k → n < k by omega) _ hlt
    | oddSO =>
      rw [Fintype.card_fin] at hle
      exact (show ∀ k : ℕ, 2 * n + 1 ≤ 2 * k → n < k by omega) _ hle
  have hd := A.finrank_range_add_finrank_ker
  rw [PrincipalPatch.dimension F b n] at hd
  change finrank F (LinearMap.range A) < 2 * n ^ 2
  omega

end Langlands.Endoscopy.Generic
