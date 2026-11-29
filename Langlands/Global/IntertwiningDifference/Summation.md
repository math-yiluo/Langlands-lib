# Translation polynomials and sums of left translates

Two elementary facts for a group `Γ` and complex functions on `Γ`, used for the sums over
`Q_w(F) \ Q(F)` in the constant-term formula of J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer. Math. Soc. 37 (2024), (6.17).

- `apply_mul_pow_mul_eq_of_leftInvariant`: let `V` be a subgroup of `Γ`, `I : Γ → ℂ` and
  `m, t ∈ Γ`. If `I(v z) = I(z)` for all `v ∈ V` and `z`, the conjugations `x ↦ m x m⁻¹` and
  `x ↦ t x t⁻¹` carry `V` into itself, and `m t = t m`, then `I(m v tᵏ z) = I(tᵏ m v z)` for every
  `v ∈ V`, `k ∈ ℕ` and `z`.
- `aeval_leftTranslationEnd_tsum_eq_zero`: let `D` be a complex polynomial with `D(T_t) I = 0`,
  where `T_t = leftTranslationEnd t`, and let `γ_c`, for `c` in an index type, be points of `Γ`
  such that `I(γ_c tᵏ z) = I(tᵏ γ_c z)` for all `c`, `k` and `z`, and such that
  `c ↦ I(γ_c g)` is summable for every `g`. Then `D(T_t)` annihilates `g ↦ ∑' c, I(γ_c g)`.

## Proof

For the first, `m` commutes with `tᵏ` and conjugation by `tᵏ` carries `V` into itself, both by
induction on `k`. Both sides
equal `I(m tᵏ z)`: `m v tᵏ z = (m v m⁻¹)(m tᵏ z)` and
`tᵏ m v z = (m (tᵏ v t⁻ᵏ) m⁻¹)(m tᵏ z)`, and the first factors lie in `V`. For the
second, `D(T_t)` applied to the sum at `y` is a finite linear combination of convergent sums; the
finite sum and the series are exchanged (`tsum_mul_left`, `Summable.tsum_finsetSum`), each term is
rewritten with the commutation hypothesis, and every summand vanishes because `D(T_t)` annihilates
`I` at `γ_c y`.
