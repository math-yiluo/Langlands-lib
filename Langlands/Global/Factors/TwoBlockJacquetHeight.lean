import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanLocalJacquetStatement

/-! # The local two-block height on parabolic Iwasawa factorizations

For `K = ℝ` or `ℂ` this module computes Shahidi's power `H(g)^s` of the module
`CuspidalPairEisensteinArchimedeanLocalJacquetStatement` on any factorization `g = p k` with `p` in
the two-block parabolic and `k` unitary. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.CuspidalPairEisenstein.LocalJacquet

open Langlands.Archimedean Langlands.GeneralLinear

variable {r t : ℕ}

/-! ## Block indices -/

theorem index_zero_val (a : Fin (r + 1)) :
    (((blockShape r t).index (0 : Fin 2) a : Fin (r + t + 2)) : ℕ) = a := by
  change (((blockShape r t).indexEquiv ⟨(0 : Fin 2), a⟩ : Fin (r + t + 2)) : ℕ) = a
  rw [BlockShape.indexEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
    finSigmaFinEquiv_apply]
  simp

theorem index_one_val (b : Fin (t + 1)) :
    (((blockShape r t).index (1 : Fin 2) b : Fin (r + t + 2)) : ℕ) = r + 1 + b := by
  change (((blockShape r t).indexEquiv ⟨(1 : Fin 2), b⟩ : Fin (r + t + 2)) : ℕ) = r + 1 + b
  rw [BlockShape.indexEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
    finSigmaFinEquiv_apply]
  change (∑ k : Fin 1, ![r + 1, t + 1] (Fin.castLE (by decide : 1 ≤ 2) k)) + (b : ℕ) = _
  rw [Fin.sum_univ_one]
  rfl

theorem index_zero_eq (a : Fin (r + 1)) :
    (blockShape r t).index (0 : Fin 2) a = ⟨a, by omega⟩ :=
  Fin.ext (index_zero_val a)

theorem index_one_eq (b : Fin (t + 1)) :
    (blockShape r t).index (1 : Fin 2) b = ⟨r + 1 + b, by omega⟩ :=
  Fin.ext (index_one_val b)

theorem block_cases (i : Fin (blockShape r t).length) : i = (0 : Fin 2) ∨ i = (1 : Fin 2) := by
  have hi : (i : ℕ) < 2 := i.isLt
  have h : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
  rcases h with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

/-- A sum over the positions of `GL_(r+t+2)` splits into the sums over the two blocks. -/
theorem sum_blocks {M : Type*} [AddCommMonoid M] (f : Fin (r + t + 2) → M) :
    ∑ k, f k = ∑ a : Fin (r + 1), f ((blockShape r t).index (0 : Fin 2) a) +
      ∑ b : Fin (t + 1), f ((blockShape r t).index (1 : Fin 2) b) := by
  have h : r + 1 + (t + 1) = r + t + 2 := by omega
  rw [← (finCongr h).sum_comp, Fin.sum_univ_add]
  congr 1
  refine Finset.sum_congr rfl fun a _ => congrArg f ?_
  exact Fin.ext (by simp [index_zero_val])

/-! ## The parabolic -/

section Ring

variable {R : Type*} [CommRing R]

/-- Upper triangular invertible matrices lie in the two-block parabolic. -/
theorem mem_parabolic_of_isUpperTriangular {g : Langlands.GeneralLinear (r + t + 2) R}
    (hg : (g : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) R).IsUpperTriangular) :
    g ∈ (blockShape r t).parabolic R := by
  rw [BlockShape.mem_parabolic_iff]
  intro i j a b hji
  apply hg
  have hi : (i : ℕ) < 2 := i.isLt
  have hji' : (j : ℕ) < i := hji
  obtain rfl : i = (1 : Fin 2) := Fin.ext (by change (i : ℕ) = 1; omega)
  obtain rfl : j = (0 : Fin 2) := Fin.ext (by change (j : ℕ) = 0; omega)
  change ((blockShape r t).index (0 : Fin 2) b : ℕ) < ((blockShape r t).index (1 : Fin 2) a : ℕ)
  rw [index_zero_val, index_one_val]
  omega

theorem parabolic_lower_zero {q : Langlands.GeneralLinear (r + t + 2) R}
    (hq : q ∈ (blockShape r t).parabolic R) (b : Fin (t + 1)) (a : Fin (r + 1)) :
    q ((blockShape r t).index (1 : Fin 2) b) ((blockShape r t).index (0 : Fin 2) a) = 0 :=
  (BlockShape.mem_parabolic_iff _ _ q).mp hq (1 : Fin 2) (0 : Fin 2) b a
    (show (0 : ℕ) < 1 from Nat.zero_lt_one)

end Ring

/-! ## The modulus -/

variable {K : Type} [RCLike K]

theorem normalizedAbs_mul (x y : K) : normalizedAbs K (x * y) = normalizedAbs K x * normalizedAbs K y := by
  simp only [normalizedAbs, norm_mul, mul_pow]

theorem normalizedAbs_pos {x : K} (hx : x ≠ 0) : 0 < normalizedAbs K x :=
  pow_pos (norm_pos_iff.mpr hx) _

theorem leviModulus_pos (m : (blockShape r t).Levi K) : 0 < leviModulus K r t m := by
  have h0 : (m (0 : Fin 2)).val.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (m (0 : Fin 2)).isUnit).ne_zero
  have h1 : (m (1 : Fin 2)).val.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (m (1 : Fin 2)).isUnit).ne_zero
  exact div_pos (pow_pos (normalizedAbs_pos h0) _) (pow_pos (normalizedAbs_pos h1) _)

theorem leviModulus_mul (m m' : (blockShape r t).Levi K) :
    leviModulus K r t (m * m') = leviModulus K r t m * leviModulus K r t m' := by
  change normalizedAbs K ((m (0 : Fin 2)) * (m' (0 : Fin 2))).val.det ^ (t + 1) /
      normalizedAbs K ((m (1 : Fin 2)) * (m' (1 : Fin 2))).val.det ^ (r + 1) =
    (normalizedAbs K (m (0 : Fin 2)).val.det ^ (t + 1) /
      normalizedAbs K (m (1 : Fin 2)).val.det ^ (r + 1)) *
    (normalizedAbs K (m' (0 : Fin 2)).val.det ^ (t + 1) /
      normalizedAbs K (m' (1 : Fin 2)).val.det ^ (r + 1))
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, normalizedAbs_mul,
    normalizedAbs_mul, mul_pow, mul_pow]
  ring

/-! ## Unitary elements of the parabolic -/

theorem levi_zero_unitary (q : (blockShape r t).parabolic K)
    (hq : q.val ∈ unitaryCompact K (r + t + 2)) :
    star ((blockShape r t).leviProjection K q (0 : Fin 2)).val *
      ((blockShape r t).leviProjection K q (0 : Fin 2)).val = 1 := by
  have h := (mem_unitaryCompact_iff K (r + t + 2) q.val).mp hq
  ext a a'
  have he := congrArg (fun M : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K =>
    M ((blockShape r t).index (0 : Fin 2) a) ((blockShape r t).index (0 : Fin 2) a')) h
  simp only [Matrix.mul_apply, Matrix.star_apply] at he
  rw [sum_blocks] at he
  simp only [parabolic_lower_zero q.property, star_zero, zero_mul, Finset.sum_const_zero,
    add_zero] at he
  simp only [Matrix.mul_apply, Matrix.star_apply, BlockShape.leviProjection_apply]
  refine he.trans ?_
  simp only [Matrix.one_apply, ((blockShape r t).index (0 : Fin 2)).injective.eq_iff]

theorem levi_one_unitary (q : (blockShape r t).parabolic K)
    (hq : q.val ∈ unitaryCompact K (r + t + 2)) :
    ((blockShape r t).leviProjection K q (1 : Fin 2)).val *
      star ((blockShape r t).leviProjection K q (1 : Fin 2)).val = 1 := by
  have hu : (q.val : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K) *
      star (q.val : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K) = 1 :=
    Unitary.mul_star_self_of_mem (R := Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K) hq
  ext b b'
  have he := congrArg (fun M : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K =>
    M ((blockShape r t).index (1 : Fin 2) b) ((blockShape r t).index (1 : Fin 2) b')) hu
  simp only [Matrix.mul_apply, Matrix.star_apply] at he
  rw [sum_blocks] at he
  simp only [parabolic_lower_zero q.property, star_zero, mul_zero, Finset.sum_const_zero,
    zero_add] at he
  simp only [Matrix.mul_apply, Matrix.star_apply, BlockShape.leviProjection_apply]
  refine he.trans ?_
  simp only [Matrix.one_apply, ((blockShape r t).index (1 : Fin 2)).injective.eq_iff]

theorem norm_det_eq_one_of_star_mul {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (h : star A * A = 1) : ‖A.det‖ = 1 := by
  have h2 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, Matrix.det_one,
    RCLike.star_def, RCLike.conj_mul] at h2
  have h3 : ‖A.det‖ ^ 2 = 1 := by exact_mod_cast h2
  nlinarith [norm_nonneg A.det]

theorem leviModulus_eq_one_of_mem_unitaryCompact (q : (blockShape r t).parabolic K)
    (hq : q.val ∈ unitaryCompact K (r + t + 2)) :
    leviModulus K r t ((blockShape r t).leviProjection K q) = 1 := by
  have h0 := norm_det_eq_one_of_star_mul (levi_zero_unitary q hq)
  have h1 := norm_det_eq_one_of_star_mul
    (A := star ((blockShape r t).leviProjection K q (1 : Fin 2)).val)
    (by rw [star_star]; exact levi_one_unitary q hq)
  rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, norm_star] at h1
  change normalizedAbs K ((blockShape r t).leviProjection K q (0 : Fin 2)).val.det ^ (t + 1) /
      normalizedAbs K ((blockShape r t).leviProjection K q (1 : Fin 2)).val.det ^ (r + 1) = 1
  simp only [normalizedAbs, h0, h1, one_pow, div_one]

/-! ## The height -/

/-- Shahidi's height is computed by any parabolic Iwasawa factorization `g = p k`. -/
theorem heightPower_mul (s : ℂ) (p : (blockShape r t).parabolic K)
    {k : Langlands.GeneralLinear (r + t + 2) K} (hk : k ∈ unitaryCompact K (r + t + 2)) :
    heightPower K r t s (p.val * k) = Complex.exp (s / ((r + t + 2 : ℕ) : ℂ) *
      (Real.log (leviModulus K r t ((blockShape r t).leviProjection K p)) : ℂ)) := by
  have hex : ∃ p' : (blockShape r t).parabolic K, ∃ k' ∈ unitaryCompact K (r + t + 2),
      p'.val * k' = p.val * k := ⟨p, k, hk, rfl⟩
  rw [heightPower, dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨k₀, hk₀, hg₀⟩ := hex.choose_spec
  set p₀ := hex.choose
  have hmem : (p⁻¹ * p₀).val ∈ unitaryCompact K (r + t + 2) := by
    have heq : (p⁻¹ * p₀).val = k * k₀⁻¹ := by
      change p.val⁻¹ * p₀.val = k * k₀⁻¹
      calc p.val⁻¹ * p₀.val = p.val⁻¹ * (p₀.val * k₀) * k₀⁻¹ := by group
        _ = p.val⁻¹ * (p.val * k) * k₀⁻¹ := by rw [hg₀]
        _ = k * k₀⁻¹ := by group
    rw [heq]
    exact (unitaryCompact K (r + t + 2)).mul_mem hk ((unitaryCompact K (r + t + 2)).inv_mem hk₀)
  have h1 := leviModulus_eq_one_of_mem_unitaryCompact (p⁻¹ * p₀) hmem
  have hp₀ : p₀ = p * (p⁻¹ * p₀) := by group
  rw [hp₀, map_mul, leviModulus_mul, h1, mul_one]

end Langlands.Global.CuspidalPairEisenstein.LocalJacquet
