import Langlands.Algebra.RootValuation.TwistedBasis
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # The index of the twisted Cartan lattice -/

namespace Langlands.RootValuation

open Module Matrix

variable {ℓ n : ℕ}

/-- The sum of the integral Gram matrices over one period intertwines the
transpose with the inverse. Only its determinant over the integers matters. -/
private theorem periodic_charpoly (M : Matrix (Fin n) (Fin n) ℤ)
    (hℓ : 0 < ℓ) (hM : M ^ ℓ = 1) :
    M.charpoly = (M ^ (ℓ - 1)).charpoly := by
  let g := fun j : ℕ => (M ^ j)ᵀ * M ^ j
  let G := ∑ j ∈ Finset.range ℓ, g j
  have hG : G.PosDef := by
    dsimp only [G]
    rw [← Nat.sub_add_cancel hℓ, Finset.sum_range_succ']
    apply PosDef.posSemidef_add
    · apply posSemidef_sum
      intro j _
      simpa only [g, conjTranspose_eq_transpose_of_trivial] using
        posSemidef_conjTranspose_mul_self (M ^ (j + 1))
    · simpa [g] using (PosDef.one : (1 : Matrix (Fin n) (Fin n) ℤ).PosDef)
  have hinv : Mᵀ * G * M = G := by
    calc
      _ = ∑ j ∈ Finset.range ℓ, g (j + 1) := by
        simp only [G, Finset.mul_sum, Finset.sum_mul, g, pow_succ, transpose_mul, mul_assoc]
      _ = G := by
        apply add_right_cancel (b := g 0)
        rw [← Finset.sum_range_succ', Finset.sum_range_succ,
          show g ℓ = g 0 by simp only [g, hM, pow_zero]]
  rw [← M.charpoly_transpose]
  apply charpoly_eq_of_mul_eq_mul hG.det_pos.ne'
  calc
    _ = Mᵀ * G * M * M ^ (ℓ - 1) := by
      rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hℓ, hM, mul_one]
    _ = _ := by rw [hinv]

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  {w : V ≃ₗ[k] V} {ζ : k}

private theorem inverse_charpoly [FiniteDimensional k V]
    (B : Basis (Fin n) k V) (M : Matrix (Fin n) (Fin n) ℤ)
    (hℓ : 0 < ℓ) (hM : M ^ ℓ = 1)
    (hw : LinearMap.toMatrix B B w.toLinearMap = M.map (Int.castRingHom k)) :
    w.toLinearMap.charpoly = w.symm.toLinearMap.charpoly := by
  have hi : LinearMap.toMatrix B B w.symm.toLinearMap =
      (M ^ (ℓ - 1)).map (Int.castRingHom k) := by
    apply left_inv_eq_right_inv (a := LinearMap.toMatrix B B w.toLinearMap)
    · rw [← LinearMap.toMatrix_comp, LinearEquiv.symm_comp, LinearMap.toMatrix_id]
    · rw [hw, ← Matrix.map_mul, ← pow_succ', Nat.sub_add_cancel hℓ, hM,
        Matrix.map_one _ (map_zero _) (map_one _)]
  rw [← LinearMap.charpoly_toMatrix w.toLinearMap B,
    ← LinearMap.charpoly_toMatrix w.symm.toLinearMap B, hw, hi, charpoly_map, charpoly_map,
    periodic_charpoly M hℓ hM]

private theorem diagonal_of_basis (b : Basis (Fin n) k V) (f : V →ₗ[k] V) (d : Fin n → k)
    (hf : ∀ i, f (b i) = d i • b i) : LinearMap.toMatrix b b f = diagonal d := by
  ext i j
  by_cases h : i = j <;> simp [LinearMap.toMatrix_apply, hf, h]

private theorem roots_diagonal (d : Fin n → k) :
    (diagonal d).charpoly.roots = Finset.univ.val.map d := by
  rw [charpoly_diagonal]
  simpa only [Finset.prod, Multiset.map_map, Function.comp_def] using
    Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map d)

/-- The multiset of powers of a primitive root determines the multiset of
exponents in the chosen range, and therefore their sum. -/
private theorem sum_exponents (hζ : IsPrimitiveRoot ζ ℓ) (s t : Fin n → Fin ℓ)
    (h : (diagonal (fun i => ζ ^ (s i).val)).charpoly =
      (diagonal (fun i => ζ ^ (t i).val)).charpoly) :
    ∑ i, (s i).val = ∑ i, (t i).val := by
  have hp : Function.Injective (fun j : Fin ℓ => ζ ^ j.val) := fun i j hij =>
    Fin.ext (hζ.pow_inj i.isLt j.isLt hij)
  have hm : Finset.univ.val.map s = Finset.univ.val.map t := by
    apply Multiset.map_injective hp
    rw [Multiset.map_map, Multiset.map_map]
    exact (roots_diagonal _).symm.trans ((congrArg Polynomial.roots h).trans (roots_diagonal _))
  simpa only [Finset.sum, Multiset.map_map, Function.comp_def] using
    congrArg (fun a : Multiset (Fin ℓ) => (a.map Fin.val).sum) hm

/-- Rank-nullity for the diagonal matrix of `w - 1` counts the nonfixed basis vectors. -/
private theorem conductor_diagonal [FiniteDimensional k V] [DecidableEq k]
    (b : Basis (Fin n) k V) (d : Fin n → k)
    (hd : LinearMap.toMatrix b b w.toLinearMap = diagonal d) :
    conductor w = (Finset.univ.filter fun i => d i ≠ 1).card := by
  let f := w.toLinearMap - LinearMap.id
  have hr : (LinearMap.toMatrix b b f).rank = finrank k (LinearMap.range f) := by
    rw [rank_eq_finrank_range_toLin _ b b, toLin_toMatrix]
  have hc : conductor w = finrank k (LinearMap.range f) := by
    have hker : weightSpace w 1 0 = LinearMap.ker f := by simp [weightSpace, f]
    rw [conductor, hker, ← f.finrank_range_add_finrank_ker, Nat.add_sub_cancel]
  rw [hc, ← hr]
  dsimp only [f]
  rw [map_sub, hd, LinearMap.toMatrix_id, ← diagonal_one, diagonal_sub, rank_diagonal,
    Fintype.card_subtype]
  simp only [ne_eq, sub_eq_zero]

/-- Twice the sum of the shifts equals the period times the codimension
of the fixed subspace for a periodic integral action. -/
theorem twistedIndex : TwistedIndexStatement := by
  classical
  intro k V _ _ _ _ w ζ ℓ n E B M hM hw
  let s := E.shift
  let t : Fin n → Fin ℓ := fun i =>
    ⟨if (s i).val = 0 then 0 else ℓ - (s i).val, by split <;> omega⟩
  have ht (i : Fin n) : (t i).val = if (s i).val = 0 then 0 else ℓ - (s i).val := rfl
  have hinv (i : Fin n) : ζ ^ (t i).val * ζ ^ (s i).val = 1 := by
    rw [← pow_add, ht]
    split
    next h => rw [h, Nat.zero_add, pow_zero]
    · rw [Nat.sub_add_cancel (s i).isLt.le, E.primitive.pow_eq_one]
  have he (i : Fin n) : ζ ^ (s i).val • w (E.basis i) = E.basis i := by
    simpa only [weightSpace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearEquiv.coe_coe, LinearMap.id_apply, sub_eq_zero, s] using E.eigen i
  have hd : LinearMap.toMatrix E.basis E.basis w.toLinearMap =
      diagonal (fun i => ζ ^ (t i).val) := by
    apply diagonal_of_basis
    intro i
    calc
      _ = (ζ ^ (t i).val * ζ ^ (s i).val) • w (E.basis i) := by rw [hinv, one_smul]; rfl
      _ = _ := by rw [mul_smul, he]
  have hdi : LinearMap.toMatrix E.basis E.basis w.symm.toLinearMap =
      diagonal (fun i => ζ ^ (s i).val) := by
    apply diagonal_of_basis
    intro i
    apply w.injective
    rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, map_smul, he]
  have hs : ∑ i, (s i).val = ∑ i, (t i).val := by
    apply sum_exponents E.primitive
    rw [← hd, ← hdi, LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix]
    exact (inverse_charpoly B M E.period_pos hM hw).symm
  calc
    _ = ∑ i, ((s i).val + (t i).val) := by
      rw [Finset.sum_add_distrib, ← hs, two_mul]
    _ = ∑ i, if ζ ^ (t i).val ≠ 1 then ℓ else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : (s i).val = 0
      · simp [ht, h]
      · have hn : (t i).val ≠ 0 := by rw [ht, ite_eq_right h]; omega
        rw [ite_eq_left (E.primitive.pow_ne_one_of_pos_of_lt hn (t i).isLt), ht, ite_eq_right h,
          Nat.add_sub_of_le (s i).isLt.le]
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm,
        conductor_diagonal E.basis _ hd]

end Langlands.RootValuation
