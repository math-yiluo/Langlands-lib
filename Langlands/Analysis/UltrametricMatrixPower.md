# Powers of matrices near the identity over an ultrametric field

Module `Langlands.Analysis.UltrametricMatrixPower`, namespace `Langlands.UltrametricMatrix`.

Hypotheses throughout: `E` is a normed field whose distance is ultrametric
(`[NormedField E] [IsUltrametricDist E]`), and `n` is a finite index type. Square matrices
`Matrix n n E` carry Mathlib's entrywise sup norm `‖A‖ = sup_{i,j} ‖A i j‖`, opened as the
scoped instance `Matrix.Norms.Elementwise`. The module contains no definitions.

This is the elementary input used to show that an `ℓ`-adic representation is trivial on a
pro-`p` group element that is close to the identity, for `p ≠ ℓ`: over an ultrametric field a
matrix `g = 1 + X` with `‖X‖ < 1` satisfies `‖g ^ m - 1‖ = ‖X‖` whenever `m` is a unit
of norm one, so the powers `g ^ (p ^ a)` stay at the fixed distance `‖g - 1‖` from `1`.
This is the standard argument that a pro-`p` subgroup of `GL_n` over an `ℓ`-adic field meets
the congruence neighbourhood `{g : ‖g - 1‖ < 1}` only in the identity.

## Results

- `isUltrametricDist : IsUltrametricDist (Matrix n n E)`. The entrywise sup norm is the
  sup norm of `n → n → E`, so Mathlib's instance for finite products applies.
- `norm_mul_le (A B) : ‖A * B‖ ≤ ‖A‖ * ‖B‖`. Each entry `∑ k, A i k * B k j` is a finite sum
  of terms of norm at most `‖A‖ * ‖B‖`, and the ultrametric inequality for finite sums
  (`IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg`) bounds it by the same constant.
  Over an archimedean field the entrywise sup norm is not submultiplicative; the
  ultrametric hypothesis is what removes the factor `card n`.
- `norm_one_le : ‖(1 : Matrix n n E)‖ ≤ 1`, checked entry by entry (this one needs no
  ultrametric hypothesis).
- `exists_one_add_pow (X) (hX : ‖X‖ ≤ 1) (m : ℕ)`: there is `Y` with `‖Y‖ ≤ 1` and
  `(1 + X) ^ m = 1 + m • X + X * X * Y`. By induction on `m`, with
  `Y_{m+1} = m • 1 + Y_m + Y_m * X`; its norm is at most one because natural numbers have
  norm at most one in an ultrametric field (`IsUltrametricDist.norm_natCast_le_one`) and
  by `norm_mul_le`. The identity itself is checked by `noncomm_ring` after
  `pow_succ` and `succ_nsmul`.
- `norm_one_add_pow_sub_one (X) (hX : ‖X‖ < 1) (hm : ‖(m : E)‖ = 1)`:
  `‖(1 + X) ^ m - 1‖ = ‖X‖`. From the expansion, `(1 + X) ^ m - 1 = m • X + X * X * Y`.
  The first term has norm `‖(m : E)‖ * ‖X‖ = ‖X‖`; if `X ≠ 0`, the second has norm at
  most `‖X‖ ^ 2 < ‖X‖`, and in an ultrametric space a sum of two terms of different norms
  has the larger norm (`IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm`).
- `eq_one_of_forall_exists_norm_pow_sub_one_lt (g) (hg : ‖g - 1‖ < 1) (hp : ‖(p : E)‖ = 1)
  (h : ∀ ε > 0, ∃ a, ‖g ^ (p ^ a) - 1‖ < ε) : g = 1`. Applying the previous result to
  `X = g - 1` and `m = p ^ a` (which has norm `‖(p : E)‖ ^ a = 1`) gives
  `‖g ^ (p ^ a) - 1‖ = ‖g - 1‖` for every `a`; taking `ε = ‖g - 1‖` in `h` forces
  `‖g - 1‖ = 0`.
