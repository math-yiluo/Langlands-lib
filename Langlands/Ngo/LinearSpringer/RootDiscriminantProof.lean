import Langlands.Ngo.LinearSpringer.RootDiscriminantStatement
import Mathlib.LinearAlgebra.Lagrange

/-! # The root discriminant of `GL_r` at diagonal matrices -/

universe u v

namespace Langlands.Ngo.LinearSpringer

open Polynomial Finset

/-- The evaluation at `diag(z)` sends the differential of a character to the sum of its
coordinates weighted by `z`. -/
theorem diagonalEvaluation_toralLinear (k : Type u) [Field k] (r : ℕ) {S : Type v}
    [CommRing S] (z : Fin r → S) (χ : diagonalCharacters k r) :
    diagonalEvaluation k r z (toralLinear S χ) =
      ∑ i, GroupScheme.GeneralLinear.characterCoordEquiv (Fin r) k χ i • z i := by
  simp [diagonalEvaluation, toralLinear, Fintype.linearCombination_apply]

/-- The root with coordinates `e_i - e_j` takes the value `z_i - z_j`. -/
theorem sum_rootCoord_smul {S : Type v} [AddCommGroup S] {r : ℕ} (p : Fin r × Fin r)
    (z : Fin r → S) :
    ∑ c, GroupScheme.GeneralLinear.rootCoord p c • z c = z p.1 - z p.2 := by
  simp [GroupScheme.GeneralLinear.rootCoord, sub_smul, Finset.sum_sub_distrib, Pi.single_apply,
    ite_smul]

/-- The product of all roots of `GL_r` at `diag(z)`, over any commutative ring. -/
theorem diagonalEvaluation_rootDiscriminant (k : Type u) [Field k] (r : ℕ) {S : Type v}
    [CommRing S] (z : Fin r → S) :
    diagonalEvaluation k r z
        (rootDiscriminant S (GroupScheme.GeneralLinear.rootDatum (Fin r) k)).val =
      ∏ i, ∏ j ∈ ({i}ᶜ : Finset (Fin r)), (z i - z j) := by
  classical
  rw [rootDiscriminant_val, map_prod]
  simp only [diagonalEvaluation_toralLinear,
    GroupScheme.GeneralLinear.characterCoordEquiv_rootDatum_root, sum_rootCoord_smul]
  rw [← Finset.prod_subtype (univ.filter fun p : Fin r × Fin r => p.1 ≠ p.2) (by simp)
    (fun p => z p.1 - z p.2)]
  exact Finset.prod_finset_product' (univ.filter fun p : Fin r × Fin r => p.1 ≠ p.2) univ
    (fun i => ({i}ᶜ : Finset (Fin r))) (fun p => by simp [ne_comm])
    (f := fun i j => z i - z j)

/-- `∏_{i ≠ j} (z_i - z_j)` is `(-1)^{r(r-1)/2}` times the discriminant of `∏ (X - z_i)`. -/
theorem prod_offDiag_sub_eq_discr {S : Type v} [Field S] {r : ℕ} (z : Fin r → S) :
    ∏ i, ∏ j ∈ ({i}ᶜ : Finset (Fin r)), (z i - z j) =
      (-1) ^ (r * (r - 1) / 2) * (∏ i, (X - C (z i))).discr := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simpa using (discr_C (1 : S)).symm
  set f : S[X] := ∏ i, (X - C (z i)) with hf
  have hfm : f.Monic := Lagrange.nodal_monic
  have hdeg : f.natDegree = r := by
    rw [hf, ← Lagrange.nodal_eq, Lagrange.natDegree_nodal, card_univ, Fintype.card_fin]
  have hroots : f.roots = univ.val.map z := by
    have h : f = ((univ.val.map z).map fun a => X - C a).prod := by
      rw [Multiset.map_map]
      rfl
    rw [h, roots_multiset_prod_X_sub_C]
  have hsplit : f.Splits := Splits.prod fun i _ => Splits.X_sub_C (z i)
  have hres := resultant_eq_prod_eval f (derivative f) (f.natDegree - 1)
    (natDegree_derivative_le f) hsplit
  rw [resultant_deriv (by rw [← natDegree_pos_iff_degree_pos, hdeg]; exact hr),
    hfm.leadingCoeff, one_pow, one_mul, mul_one, hroots, Multiset.map_map, hdeg] at hres
  rw [hres]
  change _ = ∏ i, eval (z i) (derivative f)
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hf, ← Lagrange.nodal_eq, Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ i),
    Lagrange.eval_nodal, Finset.compl_eq_univ_sdiff, Finset.sdiff_singleton_eq_erase]

/-- Ngô's discriminant function for `GL_r` at a diagonal matrix. -/
theorem diagonalRootDiscriminant : RootDiscriminantStatement.{u, v} := by
  intro k _ r S _ z
  exact ⟨diagonalEvaluation_rootDiscriminant k r z,
    (diagonalEvaluation_rootDiscriminant k r z).trans (prod_offDiag_sub_eq_discr z)⟩

end Langlands.Ngo.LinearSpringer
