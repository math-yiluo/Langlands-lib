# Every rational value occurs in the separable closure of a local field

Let `F` be a nonarchimedean local field, `Ω = SeparableClosure F`, and let
`ord` be the extension valuation `algebraicExtensionAddValuation F Ω` with
values in `WithTop ℝ`, normalized so that integers occur
(`algebraicExtensionAddValuation_exists_integer_value`). The theorem
`exists_ord_eq_rat` proves that the value group contains `ℚ` by giving,
for every `q : ℚ`, a nonzero `x : Ω` with `ord x = q`.

This is the converse direction to the containment of finite-extension values
in `(1/[L:F]) ℤ` proved in `FiniteGaloisExtensionValuation`. It matters in
positive characteristic `p`, where values with denominator divisible by `p`
require wild ramification. The proof obtains them by Artin–Schreier extensions.

The [scaling argument for the chart at the origin](../Endoscopy/Weighted/FacetHyperspecialFixer.md)
uses a basis to handle rational depths. It works independently of the
existence of a scalar with the prescribed valuation proved here.

## Proof

- `exists_real_ord` gives a finite real value for every nonzero element.
- In `exists_ord_div_of_cast_ne_zero`, if `n` is nonzero in `Ω`, the polynomial
  `X ^ n - x` is separable, so `Ω` contains a root `y`
  (`IsSepClosed.exists_pow_nat_eq`), and `n * ord y = ord x` gives
  `ord y = ord x / n`.
- In `exists_ord_div_char_of_neg`, in characteristic `p ≥ 2`, for `x` of negative
  value `r`, the Artin–Schreier polynomial `X ^ p - X - x` is separable and has
  a root `y` in `Ω`
  (`IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C'`). If `ord y ≥ 0`
  then `ord x = ord (y ^ p - y) ≥ 0`, a contradiction. Thus `ord y < 0`, hence
  `ord (y ^ p) = p * ord y < ord y` and the strict ultrametric inequality gives
  `p * ord y = ord x`.
- `exists_ord_div_char` extends this conclusion to every value. The element
  `1` has value `0`, and passing to inverses handles positive values.
- `exists_ord_eq_int_div` realizes the value `m / n` for an integer `m` and
  `n > 0` by strong induction on `n`. Start from an element of value `m`. If
  `n` is nonzero in `Ω`, take an `n`-th root. Otherwise the characteristic `p`
  of `Ω` satisfies `p ≥ 2` and divides `n = p * n₁`. By induction
  `m / n₁` occurs, and one Artin–Schreier step divides it by `p`.
- `exists_ord_eq_rat` writes `q = q.num / q.den`.

The argument uses the standard construction of rational values in a separable
closure of a discretely valued field. Separable radicals give tame values and
Artin–Schreier extensions give `p`-power denominators in characteristic `p`.
