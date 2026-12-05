import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductRealTwist
import Langlands.Covering.KazhdanPatterson.CoveredLeviPowerIndex
import Langlands.Representation.Geometric.WeylDefinitions
import Langlands.Representation.Geometric.WeylMinimalRepresentativeProof
import Langlands.Representation.Geometric.BruhatDescent
import Langlands.AllField.Representation.Geometric.PadicParabolicBruhatProof
import Langlands.Group.GL.ReverseBlocks

/-! # Block real-power characters on lifted diagonal elements -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

section Character

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (B : BlockShape r) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

/-- On an element of the covered Levi whose image is the diagonal matrix with entries `d`, the
block real-power character with exponents `α` is `∏ₖ |dₖ|^{α(i(k))}`, where `i(k)` is the block
containing the coordinate `k`. -/
theorem coe_coveredLeviBlockRealPowerCharacter_of_diagonal (α : Fin B.length → ℝ)
    (x : leviPreimage B σ) (d : Fin r → Fˣ)
    (hx : ∀ k l, projection σ x.val k l = if k = l then (d k : F) else 0) :
    (coveredLeviBlockRealPowerCharacter B σ α x : ℂ) =
      ((∏ k, LocalField.residueNormalizedAbsoluteValue F (d k : F) ^
        α (Geometric.blockIndex B k) : ℝ) : ℂ) := by
  rw [coe_coveredLeviBlockRealPowerCharacter]
  congr 1
  have hdet : ∀ i, (determinant (coveredLeviBlockProjection B σ x i) : F) =
      ∏ a, (d (B.index i a) : F) := by
    intro i
    have hm : ((coveredLeviBlockProjection B σ x i : GeneralLinear (B.size i) F) :
        Matrix (Fin (B.size i)) (Fin (B.size i)) F) =
        Matrix.diagonal (fun a => (d (B.index i a) : F)) := by
      ext a b
      have h := BlockShape.leviEmbedding_apply_same B F (coveredLeviBlockProjection B σ x) i a b
      rw [leviEmbedding_coveredLeviBlockProjection, hx] at h
      rw [Matrix.diagonal_apply, ← h]
      simp only [(B.index i).injective.eq_iff]
    rw [Matrix.GeneralLinearGroup.val_det_apply, hm, Matrix.det_diagonal]
  symm
  rw [← Equiv.prod_comp B.indexEquiv
    (fun k => LocalField.residueNormalizedAbsoluteValue F (d k : F) ^
      α (Geometric.blockIndex B k)), Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hdet i, map_prod, ← Real.finsetProd_rpow _ _ (fun _ _ => AbsoluteValue.nonneg _ _)]
  refine Finset.prod_congr rfl fun a _ => ?_
  change _ ^ α (Geometric.blockIndex B (B.index i a)) = _
  rw [Geometric.blockIndex_index]
  rfl

end Character

section SumOfSquares

/-- `∑ cₖ² - ∑ cₖ c_{π k} = ½ ∑ (cₖ - c_{π k})²` for a permutation `π`. -/
theorem sum_sq_sub_sum_mul_perm {ι : Type*} [Fintype ι] (c : ι → ℝ) (π : Equiv.Perm ι) :
    ∑ k, c k ^ 2 - ∑ k, c k * c (π k) = (∑ k, (c k - c (π k)) ^ 2) / 2 := by
  have h : ∑ k, c (π k) ^ 2 = ∑ k, c k ^ 2 := Equiv.sum_comp π (fun k => c k ^ 2)
  have h2 : ∑ k, (c k - c (π k)) ^ 2 =
      ∑ k, c k ^ 2 - 2 * ∑ k, c k * c (π k) + ∑ k, c (π k) ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h2, h]
  ring

/-- If a permutation moves some value of `c`, then `∑ cₖ c_{π k} < ∑ cₖ²`. -/
theorem sum_mul_perm_lt_sum_sq {ι : Type*} [Fintype ι] (c : ι → ℝ) (π : Equiv.Perm ι)
    (h : ∃ k, c k ≠ c (π k)) :
    ∑ k, c k * c (π k) < ∑ k, c k ^ 2 := by
  have hpos : 0 < ∑ k, (c k - c (π k)) ^ 2 := by
    obtain ⟨k, hk⟩ := h
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨k, Finset.mem_univ _,
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hk)))⟩
  have := sum_sq_sub_sum_mul_perm c π
  linarith

end SumOfSquares

section ReverseRepresentative

/-- The block-reversal permutation is a minimal representative from the reversed shape to the
original shape. -/
theorem reversePermutation_isMinimalRepresentative_reverse {r : ℕ} (B : BlockShape r) :
    Geometric.IsMinimalRepresentative B.reverse B B.reversePermutation := by
  constructor
  · intro i a b hab
    have ha := B.reversePermutation_index i a
    have hb := B.reversePermutation_index i b
    change B.reversePermutation (B.reverse.index i a) <
      B.reversePermutation (B.reverse.index i b)
    rw [ha, hb]
    exact Geometric.index_strictMono B i.rev hab
  · intro j
    obtain ⟨i, rfl⟩ := Fin.rev_surjective j
    intro a b hab
    simp only [B.reversePermutation_symm_index]
    exact Geometric.index_strictMono B.reverse i hab

/-- A minimal representative from the reversed shape `B.reverse` to `B` lying in the coset
`W_B · w_B` of the block-reversal permutation `w_B` equals `w_B`. -/
theorem eq_reversePermutation_of_mul_inv_mem_blockWeyl {r : ℕ} (B : BlockShape r)
    {π : Equiv.Perm (Fin r)} (hπ : Geometric.IsMinimalRepresentative B.reverse B π)
    (h : B.reversePermutation * π⁻¹ ∈ Geometric.blockWeyl B) :
    π = B.reversePermutation := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    exact Subsingleton.elim _ _
  have hk : π * B.reversePermutation⁻¹ ∈ Geometric.blockWeyl B := by
    have := (Geometric.blockWeyl B).inv_mem h
    rwa [mul_inv_rev, inv_inv] at this
  have hinj := (AllField.Geometric.padicParabolicBruhat ℚ r hr B.reverse B).1
    (a₁ := ⟨π, hπ⟩) (a₂ := ⟨B.reversePermutation, reversePermutation_isMinimalRepresentative_reverse B⟩)
    (DoubleCoset.eq.mpr ⟨1, (B.reverse.parabolic ℚ).one_mem, _,
      Geometric.permutation_mem_parabolic_of_mem_blockWeyl ℚ B hk, by
        rw [one_mul, map_mul, map_inv]
        exact (inv_mul_cancel_left _ _).symm⟩)
  exact congrArg Subtype.val hinj

end ReverseRepresentative

end Langlands.KazhdanPatterson
