import Langlands.Endoscopy.Weighted.ToralCentralizersProof
import Langlands.Endoscopy.Weighted.ToralOrbit

/-! # Stabilizers on a single root hyperplane -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo

variable {D : BasedDatum} {K : Type*} [Field K] (Z : ToralPoint D K) (i : D.I)

/-- The roots vanishing on `Z` form the pair through `i`. -/
def ToralRootWall : Prop := Z (D.datum.root i) = 0 ∧
  ∀ j, Z (D.datum.root j) = 0 → D.datum.root j = D.datum.root i ∨
    D.datum.root j = -D.datum.root i

namespace ToralRootWall
variable {Z i} (h : ToralRootWall Z i)

private theorem trivial_of_fixed_root (hW : IsUnit (Nat.card D.datum.weylGroup : K))
    {S : Set D.I} (w : D.X ≃ₗ[ℤ] D.X) (hw : w ∈ leviWeyl D S)
    (hf : ∀ x, Z (w x) = Z x) (hr : w (D.datum.root i) = D.datum.root i)
    (hz : ToralRootWall Z i) : w = 1 := by
  have hmem : w ∈ ((RootPairing.Equiv.weightHom D.datum).domRestrict D.datum.weylGroup).range := by
    rw [RootPairing.range_weylGroup_weightHom]
    exact Subgroup.closure_mono (Set.image_subset_range _ _) hw
  obtain ⟨g, rfl⟩ := hmem
  by_cases hg : g = 1
  · rw [hg, map_one]
  obtain ⟨j, hj⟩ := exists_root_sum_pow_smul_eq_zero D.datum g hg
  have hinv (n : ℕ) (x : D.X) : Z (g ^ n • x) = Z x := by
    induction n with
    | zero => rw [pow_zero, one_smul]
    | succ n ih => rw [pow_succ', mul_smul]; exact (hf _).trans ih
  have he := congrArg Z hj
  simp only [map_sum, hinv, Finset.sum_const, Finset.card_range, map_zero, nsmul_eq_mul] at he
  have hu : IsUnit (orderOf g : K) :=
    isUnit_of_dvd_unit (map_dvd (Nat.castRingHom K) (orderOf_dvd_natCard g)) hW
  have hjfix : g • D.datum.root j = D.datum.root j := by
    rcases hz.2 j ((mul_eq_zero.mp he).resolve_left hu.ne_zero) with hji | hji
    · rw [hji]; exact hr
    · rw [hji, smul_neg]; exact congrArg Neg.neg hr
  have hjpow (n : ℕ) : g ^ n • D.datum.root j = D.datum.root j := by
    induction n with
    | zero => rw [pow_zero, one_smul]
    | succ n ih => rw [pow_succ, mul_smul, hjfix, ih]
  simp only [hjpow, Finset.sum_const, Finset.card_range] at hj
  have hn : orderOf g ≠ 0 := fun he => hu.ne_zero (by rw [he, Nat.cast_zero])
  have hj0 := congrArg (D.datum.coroot' j) hj
  rw [map_nsmul, RootPairing.root_coroot'_eq_pairing, RootPairing.pairing_same,
    map_zero, nsmul_eq_mul] at hj0
  exact (mul_ne_zero (Int.natCast_ne_zero.mpr hn) (by norm_num) hj0).elim

include h in
theorem stabilizer (hW : IsUnit (Nat.card D.datum.weylGroup : K))
    {S : Set D.I} (hi : i ∈ S) (w : D.X ≃ₗ[ℤ] D.X) (hw : w ∈ leviWeyl D S)
    (hf : ∀ x, Z (w x) = Z x) : w = 1 ∨ w = D.datum.reflection i := by
  have hr : ∃ j, w (D.datum.root i) = D.datum.root j := by
    have hmem : w ∈ ((RootPairing.Equiv.weightHom D.datum).domRestrict D.datum.weylGroup).range := by
      rw [RootPairing.range_weylGroup_weightHom]
      exact Subgroup.closure_mono (Set.image_subset_range _ _) hw
    obtain ⟨g, rfl⟩ := hmem
    exact ⟨_, D.datum.weylGroup_apply_root g i⟩
  obtain ⟨j, hj⟩ := hr
  rcases h.2 j (by rw [← hj, hf, h.1]) with he | he
  · exact Or.inl (trivial_of_fixed_root hW w hw hf (hj.trans he) h)
  right
  apply mul_inv_eq_one.mp
  rw [D.datum.reflection_inv]
  apply trivial_of_fixed_root hW _ (mul_mem hw (Subgroup.subset_closure ⟨i, hi, rfl⟩)) _ _ h
  · intro x
    rw [LinearEquiv.mul_apply, hf, D.datum.reflection_apply, map_sub, map_smul, h.1,
      smul_zero, sub_zero]
  · rw [LinearEquiv.mul_apply, D.datum.reflection_apply_self, map_neg, hj, he, neg_neg]

end ToralRootWall
end Langlands.Endoscopy.Weighted
