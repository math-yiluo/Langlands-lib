import Langlands.Automorphic.Unramified.MatrixTraceGeneratingSeriesProof
import Langlands.Representation.RealReductive.UnitaryCartan.CasimirShift.CharacterPolynomial
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-! # The Jacobi–Trudi polynomial in power traces -/

noncomputable section

open Finset MvPolynomial Langlands.GeneralLinear.Spherical Langlands.Automorphic.Unramified

namespace Langlands.RealReductive.UnitaryCasimir

variable {n : ℕ}

/-- Substitute the first `n` power sums into a polynomial in `n` variables. -/
def powerSumSubstitution : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  aeval fun a : Fin n => psum (Fin n) ℂ (a.val + 1)

/-- Every symmetric polynomial over `ℂ` is a polynomial in the first `n` power sums. -/
theorem exists_powerSumSubstitution {P : MvPolynomial (Fin n) ℂ} (hP : P.IsSymmetric) :
    ∃ Q, powerSumSubstitution Q = P := by
  let S := (powerSumSubstitution (n := n)).range
  have he (k : ℕ) (hk : k ≤ n) : esymm (Fin n) ℂ k ∈ S := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases h0 : k = 0
      · simp [h0]
      have hn : (k : ℂ) ≠ 0 := by exact_mod_cast h0
      have hrew : esymm (Fin n) ℂ k = C ((k : ℂ)⁻¹) * ((k : MvPolynomial (Fin n) ℂ) *
          esymm (Fin n) ℂ k) := by
        rw [← mul_assoc, ← map_natCast (C : ℂ →+* MvPolynomial (Fin n) ℂ),
          ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]
      rw [hrew, mul_esymm_eq_sum]
      apply S.mul_mem (S.algebraMap_mem _) (S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _) ?_)
      apply S.sum_mem
      intro b hb
      have h1 := (mem_filter.mp hb).2
      have hadd := mem_antidiagonal.mp (mem_filter.mp hb).1
      have h2 : b.2 - 1 < n := by omega
      have hv : (b.2 - 1) + 1 = b.2 := by omega
      have hp : psum (Fin n) ℂ b.2 ∈ S := by
        refine ⟨X (⟨b.2 - 1, h2⟩ : Fin n), ?_⟩
        simp [powerSumSubstitution, hv]
      exact S.mul_mem (S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _) (ih b.1 h1 (by omega))) hp
  obtain ⟨Q, hQ⟩ := (esymmAlgHom_fin_bijective ℂ n).2 ⟨P, hP⟩
  have heval : aeval (fun a : Fin n => esymm (Fin n) ℂ (a.val + 1)) Q = P :=
    (esymmAlgHom_apply Q).symm.trans (congrArg Subtype.val hQ)
  change P ∈ S
  rw [← heval, Subalgebra.mvPolynomial_aeval_coe S
    (fun a : Fin n => ⟨esymm (Fin n) ℂ (a.val + 1), he _ a.isLt⟩) Q]
  exact Subtype.property _

private theorem jacobiTrudi_isSymmetric (α : Fin n → ℤ) : (jacobiTrudi ℂ α).IsSymmetric := by
  intro e
  rw [jacobiTrudi, AlgHom.map_det]
  congr 1
  apply Matrix.ext
  intro a b
  change rename e (completeSymm (Fin n) ℂ (α a - a + b)) =
    completeSymm (Fin n) ℂ (α a - a + b)
  unfold completeSymm
  split
  · exact hsymm_isSymmetric (Fin n) ℂ _ e
  · exact map_zero _

/-- A tuple of all characteristic roots, counted with multiplicity, gives the reverse polynomial
and every power trace simultaneously. -/
theorem exists_characteristicRoots (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ z : Fin n → ℂ,
      M.charpolyRev = ∏ a, (1 - Polynomial.C (z a) * Polynomial.X) ∧
      ∀ k : ℕ, Matrix.trace (M ^ k) = ∑ a, z a ^ k := by
  let L := M.charpoly.roots.toList
  have hL : L.length = n := by
    rw [Multiset.length_toList, ← (IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  let z : Fin n → ℂ := fun a => L.get (Fin.cast hL.symm a)
  have hz : List.ofFn z = L := by
    apply List.ext_get (by simp [hL])
    intro a ha hb
    rw [List.get_ofFn]
    rfl
  refine ⟨z, ?_, ?_⟩
  · rw [charpolyRev_eq_prod_roots, ← M.charpoly.roots.coe_toList, Multiset.map_coe, Multiset.prod_coe]
    change (L.map (fun r => 1 - Polynomial.C r * Polynomial.X)).prod = _
    rw [← hz, List.map_ofFn, List.prod_ofFn]
    rfl
  · intro k
    rw [trace_pow_eq_sum_roots_charpoly_pow, ← M.charpoly.roots.coe_toList,
      Multiset.map_coe, Multiset.sum_coe]
    change (L.map (fun r => r ^ k)).sum = _
    rw [← hz, List.map_ofFn, List.sum_ofFn]
    rfl

theorem eval_powerSumSubstitution (Q : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) :
    eval z (powerSumSubstitution Q) = eval (fun a : Fin n => ∑ j, z j ^ (a.val + 1)) Q := by
  let f : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ := aeval z
  have h : f.comp powerSumSubstitution = aeval (fun a : Fin n => ∑ j, z j ^ (a.val + 1)) := by
    ext a
    simp [f, powerSumSubstitution, psum]
  exact DFunLike.congr_fun h Q

/-- A single power-sum expression represents both the symmetric Jacobi–Trudi polynomial and its
matrix evaluation on power traces. -/
theorem exists_jacobiTrudi_powerSum (α : Fin n → ℤ) :
    ∃ Q : MvPolynomial (Fin n) ℂ, powerSumSubstitution Q = jacobiTrudi ℂ α ∧
      ∀ M : Matrix (Fin n) (Fin n) ℂ,
        matrixJacobiTrudi α M = eval (fun a : Fin n => Matrix.trace (M ^ (a.val + 1))) Q := by
  obtain ⟨Q, hQ⟩ := exists_powerSumSubstitution (jacobiTrudi_isSymmetric α)
  refine ⟨Q, hQ, fun M => ?_⟩
  obtain ⟨z, hp, ht⟩ := exists_characteristicRoots M
  rw [matrixJacobiTrudi_eq_eval α M z hp, ← hQ, eval_powerSumSubstitution]
  simp_rw [ht]

end Langlands.RealReductive.UnitaryCasimir
