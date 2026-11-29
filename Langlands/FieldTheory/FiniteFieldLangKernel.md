# The kernel of the Lang map `x ↦ x^q − x` of a finite field

Let `k₀` be a finite field with `q = Nat.card k₀` elements, `F` a field and `ι : k₀ →+* F` a
ring homomorphism. This module proves the elementary facts about the Lang isogeny
`x ↦ x^q − x` of the additive group over `k₀` that are used for Artin–Schreier–Lang equations
`x^q − x = s`. In Laumon (1987), Exemple (1.1.3), pp. 138–139, the Lang isogeny of a connected
commutative algebraic group `J` over `𝔽_q` is `L(x) = x⁻¹ Frob(x)`, an extension of `J` by
`J(𝔽_q)`. For the additive group over `k₀` (Laumon's `𝔽_q`) it is `x ↦ x^q − x`, with kernel
`k₀`. All declarations are in the namespace `Langlands.FieldTheory`.

## Results

- `add_pow_card_of_ringHom`, `sub_pow_card_of_ringHom`: `(x ± y)^q = x^q ± y^q` in `F`. The
  homomorphism `ι` makes `F` of characteristic `p = char k₀`, and `q` is a power of `p`
  (Mathlib's `FiniteField.card`, `add_pow_char_pow`, `sub_pow_char_pow`).
- `natCast_card_eq_zero_of_ringHom`: `(q : F) = 0`.
- `map_pow_card`: `(ι a)^q = ι a` for `a ∈ k₀` (Mathlib's `FiniteField.pow_card`).
- `pow_card_eq_self_iff`: the solutions of `x^q = x` in `F` are exactly the `ι a`, `a ∈ k₀`.
  The polynomial `X^q − X` over `k₀` is monic of degree `q` and its roots are the `q` elements
  of `k₀` (Mathlib's `FiniteField.roots_X_pow_card_sub_X`). So it is the product of the
  `X − a`, and evaluating this product at `x` through `ι` shows that some factor `x − ι a` vanishes.
- `exists_eq_sub_of_pow_card_sub_eq`: two solutions `x`, `y` of `x^q − x = s` differ by some
  `ι a`. The difference `y − x` solves `z^q = z`, by additivity of the `q`-th power.
- `pow_card_sub_add_map`: if `x^q − x = s`, then `(x + ι a)^q − (x + ι a) = s`.
- `separable_X_pow_card_sub_X_sub_C`: `X^q − X − C s` is separable over `F`, since its
  derivative is `q X^(q−1) − 1 = −1`.
- `exists_pow_card_sub_eq`: if `F` is separably closed, `x^q − x = s` has a solution for every
  `s ∈ F`. The polynomial `X^q − X − C s` is separable of degree `q ≥ 2`, so it has a root
  (Mathlib's `IsSepClosed.exists_root`).

## Source

- Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, `laumon-1987-fourier-weil`, SHA-256
  `c666e214ae586651b9f171f6a39d755e58f96379970ffa98bafb2d9be591fc8e`, (1.1.3), pp. 138–139.

The module imports Mathlib's `Mathlib.FieldTheory.Finite.Basic` and
`Mathlib.FieldTheory.IsSepClosed` only.
