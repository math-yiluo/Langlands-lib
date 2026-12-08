import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedPairingSplit

/-! # Compact rotations and the parabolic trace -/

noncomputable section

open scoped Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean LeviTensor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ}

/-- The skew-Hermitian rotation with lower entry `c` in row `b`, column `a`. -/
def compactRotation (a b : Fin N) : F →ₗ[ℝ] Matrix (Fin N) (Fin N) F where
  toFun c := Matrix.single b a c - Matrix.single a b (star c)
  map_add' c d := by
    simp only [star_add, Matrix.single_add]
    abel
  map_smul' r c := by
    simp only [RingHom.id_apply, smul_sub, Matrix.smul_single, star_smul, star_trivial]

theorem compactRotation_mem_skewAdjoint (a b : Fin N) (c : F) :
    compactRotation a b c ∈ skewAdjoint (Matrix (Fin N) (Fin N) F) := by
  rw [skewAdjoint.mem_iff]
  ext i j
  simp only [compactRotation, LinearMap.coe_mk, AddHom.coe_mk, Matrix.star_apply,
    Matrix.sub_apply, Matrix.neg_apply, star_sub, Matrix.single_apply, apply_ite (f := star),
    star_zero, star_star]
  simp only [@and_comm (a = j) (b = i), @and_comm (b = j) (a = i), neg_sub]

theorem compactRotation_comm_apply (Y : Matrix (Fin N) (Fin N) F) {a b : Fin N}
    (hab : a ≠ b) (c : F) :
    (compactRotation a b c * Y - Y * compactRotation a b c) b a =
      c * (Y a a - Y b b) := by
  change ((Matrix.single b a c - Matrix.single a b (star c)) * Y -
    Y * (Matrix.single b a c - Matrix.single a b (star c))) b a = _
  simp only [Matrix.sub_apply, sub_mul, mul_sub, Matrix.single_mul_apply_same,
    Matrix.mul_single_apply_same, Matrix.single_mul_apply_of_ne _ _ _ _ _ hab.symm,
    Matrix.mul_single_apply_of_ne _ _ _ _ _ hab, sub_zero]
  ring

private theorem compactRotation_decompose (a b : Fin N) (c : F) :
    compactRotation a b c =
      RCLike.re c • compactRotation a b (1 : F) + RCLike.im c • compactRotation a b RCLike.I := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  simpa only [RCLike.real_smul_eq_coe_mul, mul_one] using (RCLike.re_add_im c).symm

/-- The compact part of a matrix direction is the sum of its rotations across distinct
  diagonal blocks, in real and imaginary coordinates. -/
theorem compactPart_eq_sum_rotations (B : BlockShape N) (Y : Matrix (Fin N) (Fin N) F) :
    compactPart B Y = ∑ a, ∑ b, if B.coordinateBlock a < B.coordinateBlock b then
      RCLike.re (Y b a) • compactRotation a b (1 : F) +
        RCLike.im (Y b a) • compactRotation a b RCLike.I else 0 := by
  let L : Matrix (Fin N) (Fin N) F := Matrix.of fun b a =>
    if B.coordinateBlock a < B.coordinateBlock b then Y b a else 0
  have hl : compactPart B Y = L - star L := by
    ext b a
    simp only [compactPart, L, Matrix.of_apply, Matrix.sub_apply, Matrix.star_apply]
    by_cases h : B.coordinateBlock a < B.coordinateBlock b
    · simp [h, not_lt.mpr h.le]
    · by_cases h' : B.coordinateBlock b < B.coordinateBlock a <;> simp [h, h']
  have hL : L = ∑ a, ∑ b, if B.coordinateBlock a < B.coordinateBlock b then
      Matrix.single b a (Y b a) else 0 := by
    calc
      L = ∑ b, ∑ a, Matrix.single b a (L b a) := Matrix.matrix_eq_sum_single _
      _ = ∑ a, ∑ b, Matrix.single b a (L b a) := Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        by_cases hab : B.coordinateBlock a < B.coordinateBlock b <;> simp [L, hab]
  rw [hl, hL]
  simp only [star_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : B.coordinateBlock a < B.coordinateBlock b
  · simp only [hab, ↓reduceIte]
    have hs : star (Matrix.single b a (Y b a)) = Matrix.single a b (star (Y b a)) := by
      ext i j
      simp only [Matrix.star_apply, Matrix.single_apply, apply_ite (f := star), star_zero]
      simp only [@and_comm (b = j) (a = i)]
    rw [hs]
    exact compactRotation_decompose a b (Y b a)
  · simp [hab]

private theorem sum_coordinates {A : Type*} [AddCommMonoid A] (B : BlockShape N)
    (x : Fin N → A) : (∑ a, x a) = ∑ i, ∑ a, x (B.index i a) := by
  rw [← Fintype.sum_sigma (fun p : B.Index => x (B.index p.1 p.2))]
  exact Fintype.sum_equiv B.indexEquiv.symm _ _ fun a => by
    change x a = x (B.indexEquiv (B.indexEquiv.symm a))
    rw [Equiv.apply_symm_apply]

private theorem sum_block_sizes (B : BlockShape N) (p : Fin B.length → Prop) [DecidablePred p]
    (r : ℝ) :
    (∑ a : Fin N, if p (B.coordinateBlock a) then r else 0) =
      r * ((∑ i ∈ Finset.univ.filter p, B.size i : ℕ) : ℝ) := by
  rw [sum_coordinates B]
  simp only [coordinateBlock_index, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : p i <;> simp [hi, nsmul_eq_mul, mul_comm]

private theorem blockHalfExponent_eq_sum_sub (B : BlockShape N) (x : Fin N → ℝ) :
    (∑ a, ∑ b, if B.coordinateBlock a < B.coordinateBlock b then x a - x b else 0) =
      ∑ i, (∑ a, x (B.index i a)) * (2 * blockHalfExponent B.size i) := by
  have hs : ∀ a b : Fin N,
      (if B.coordinateBlock a < B.coordinateBlock b then x a - x b else 0) =
        (if B.coordinateBlock a < B.coordinateBlock b then x a else 0) -
        (if B.coordinateBlock a < B.coordinateBlock b then x b else 0) := by
    intro a b
    split_ifs <;> simp
  simp only [hs, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun a b => if B.coordinateBlock a < B.coordinateBlock b
      then x b else 0)]
  have hafter (a : Fin N) := sum_block_sizes B (B.coordinateBlock a < ·) (x a)
  have hbefore (a : Fin N) := sum_block_sizes B (· < B.coordinateBlock a) (x a)
  simp only [hafter, hbefore]
  rw [← Finset.sum_sub_distrib, sum_coordinates B]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [coordinateBlock_index, blockHalfExponent]
  ring

/-- The divergence weights of the rotations give the derivative of the parabolic modulus. -/
theorem parabolicModularTrace_eq_sum (B : BlockShape N) (Y : Matrix (Fin N) (Fin N) F) :
    parabolicModularTrace B Y =
      ∑ a, ∑ b, if B.coordinateBlock a < B.coordinateBlock b then
        (Module.finrank ℝ F : ℝ) * RCLike.re (Y a a - Y b b) else 0 := by
  simp only [parabolicModularTrace, map_sub, mul_sub]
  rw [blockHalfExponent_eq_sum_sub B
    (fun a => (Module.finrank ℝ F : ℝ) * RCLike.re (Y a a))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [diagBlock, Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply,
    map_sum, Finset.mul_sum]

end Langlands.NormalizedIntertwining.Archimedean
