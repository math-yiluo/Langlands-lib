import Langlands.Group.GL.BruhatNormalMatrixDirections
import Langlands.Group.GL.UpperBruhatFiltration
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Monoid

/-! # The Weyl sum after exceptional normalization -/

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Langlands.GeneralLinear
open scoped Topology

universe u

variable {r : ℕ}

private def positiveRoots (r : ℕ) : Finset (Fin r × Fin r) :=
  Finset.univ.filter fun p => p.1 < p.2

local notation "P" => positiveRoots r

private theorem inversion_subset_positive (w : Equiv.Perm (Fin r)) :
    permutationInversions r w ⊆ P := by
  intro p hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((mem_permutationInversions_iff r w p).mp hp).1⟩

private theorem revPerm_inverse_inversions :
    permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹ = P := by
  ext p
  simp [positiveRoots, mem_permutationInversions_iff, Equiv.Perm.inv_def,
    Fin.revPerm_symm, Fin.rev_lt_rev]

private theorem exists_simple_outside_inverse_inversions
    (w : Equiv.Perm (Fin r)) (hw : w ≠ Fin.revPerm) :
    ∃ p ∈ P \ permutationInversions r w⁻¹, p.2.val = p.1.val + 1 := by
  cases r with
  | zero => exact (hw (Subsingleton.elim _ _)).elim
  | succ k =>
    obtain ⟨i, hi⟩ := exists_simple_bruhatNormalEntry w hw
    refine ⟨(i.castSucc, i.succ), Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hi.1⟩, ?_⟩, rfl⟩
    exact fun h => hi.2.not_gt ((mem_permutationInversions_iff _ _ _).mp h).2

variable {X : Type u} (F : Filter X)
  (Λ : Fin r × Fin r → X → ℂ) (a : Fin r × Fin r → ℂ)
  (M H : Equiv.Perm (Fin r) → X → ℂ) (b : Equiv.Perm (Fin r) → ℂ)

/-- In a Weyl expansion with a root factor over the inversion set of each term, the exceptional
normalization leaves only the limit of the regular factor of the longest term. -/
abbrev KPExceptionalWeylSumLimit : Prop :=
  (∀ p ∈ P, Tendsto (fun ν => (Λ p ν)⁻¹) F (𝓝 (a p))) →
  (∀ p : Fin r × Fin r, p.2.val = p.1.val + 1 → a p = 0) →
  (∀ w, Tendsto (H w) F (𝓝 (b w))) →
  (∀ᶠ ν in F, ∀ p ∈ P, Λ p ν ≠ 0) →
  (∀ᶠ ν in F, ∀ w, M w ν = (∏ p ∈ permutationInversions r w⁻¹, Λ p ν) * H w ν) →
  Tendsto (fun ν => (∏ p ∈ P, Λ p ν)⁻¹ * ∑ w, M w ν) F (𝓝 (b Fin.revPerm)) ∧
    Tendsto (fun ν => (∏ p ∈ P, Λ p ν)⁻¹ * M Fin.revPerm ν) F (𝓝 (b Fin.revPerm))

theorem kpExceptionalWeylSumLimit : KPExceptionalWeylSumLimit F Λ a M H b := by
  intro hΛ hzero hH hnz hfac
  have hterm (w : Equiv.Perm (Fin r)) :
      Tendsto (fun ν => (∏ p ∈ P, Λ p ν)⁻¹ * M w ν) F
        (𝓝 ((∏ p ∈ P \ permutationInversions r w⁻¹, a p) * b w)) := by
    let I := permutationInversions r w⁻¹
    have hsubset : I ⊆ P := inversion_subset_positive w⁻¹
    have hprod : Tendsto (fun ν => ∏ p ∈ P \ I, (Λ p ν)⁻¹) F
        (𝓝 (∏ p ∈ P \ I, a p)) :=
      tendsto_finsetProd _ fun p hp => hΛ p (Finset.mem_sdiff.mp hp).1
    refine (hprod.mul (hH w)).congr' ?_
    filter_upwards [hnz, hfac] with ν hnzν hfacν
    have hI : (∏ p ∈ I, Λ p ν) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => hnzν p (hsubset hp)
    have hcancel : (∏ p ∈ I, (Λ p ν)⁻¹) * ((∏ p ∈ I, Λ p ν) * H w ν) = H w ν := by
      rw [Finset.prod_inv_distrib, ← mul_assoc, inv_mul_cancel₀ hI, one_mul]
    change (∏ p ∈ P \ I, (Λ p ν)⁻¹) * H w ν = (∏ p ∈ P, Λ p ν)⁻¹ * M w ν
    rw [← Finset.prod_inv_distrib, ← Finset.prod_sdiff (f := fun p => (Λ p ν)⁻¹) hsubset]
    rw [hfacν w, mul_assoc, hcancel]
  have hlong : Tendsto (fun ν => (∏ p ∈ P, Λ p ν)⁻¹ * M Fin.revPerm ν) F
      (𝓝 (b Fin.revPerm)) := by
    simpa only [revPerm_inverse_inversions, Finset.sdiff_self, Finset.prod_empty, one_mul]
      using hterm Fin.revPerm
  refine ⟨?_, hlong⟩
  have htotal : (∑ w : Equiv.Perm (Fin r), (∏ p ∈ P \ permutationInversions r w⁻¹, a p) * b w) =
      b Fin.revPerm := by
    rw [Finset.sum_eq_single Fin.revPerm]
    · simp [revPerm_inverse_inversions]
    · intro w _ hw
      obtain ⟨p, hp, hs⟩ := exists_simple_outside_inverse_inversions w hw
      rw [Finset.prod_eq_zero hp (hzero p hs), zero_mul]
    · simp
  rw [← htotal]
  simpa only [Finset.mul_sum] using (tendsto_finsetSum Finset.univ fun w _ => hterm w)

end Langlands.KazhdanPatterson
