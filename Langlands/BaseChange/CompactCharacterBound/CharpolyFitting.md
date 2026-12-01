# Characteristic polynomials along invariant decompositions

This module proves linear-algebra facts about characteristic polynomials of endomorphisms of a
finite-dimensional vector space `V` over a field `K`. Here `charpoly f` is `det(t - f)`.

- `charpoly_eq_mul_restrict`: suppose `V = N ⊕ R` (`IsCompl N R`) and `f` maps both `N` and
  `R` into themselves. Then `charpoly f` is the product of the characteristic polynomials of the
  restrictions `f|_N` and `f|_R`. The proof conjugates `f` by the linear equivalence
  `N × R ≃ V` (`Submodule.prodEquivOfIsCompl`) to the product map `f|_N × f|_R`. It then uses
  Mathlib's `LinearEquiv.charpoly_conj` and `LinearMap.charpoly_prodMap`.
- `charpoly_coeff_zero_eq_sign_det`: the constant coefficient of `charpoly f` is
  `(-1)^(dim V) det f`. This follows from Mathlib's `LinearMap.det_eq_sign_charpoly_coeff`.
- `mapsTo_ker_range_pow_of_commute`: an endomorphism `T` commuting with `A` maps
  `ker A^m` and `range A^m` into themselves. This lemma needs no finite-dimensionality.

## Coefficients of a product of commuting endomorphisms

`charpoly_mul_coeff_of_commute` treats commuting endomorphisms `A` and `Φ` of `V`. Write `d` for
the multiplicity of the root `0` of `charpoly A` (`natTrailingDegree`). The theorem gives a
`Φ`-invariant subspace `R` with two properties:

1. the multiplicity of `0` as a root of `charpoly (A Φ)` is at least `d`;
2. for every `k ≤ d`, the `t^k` coefficient of `charpoly (A Φ)` is the `t^k` coefficient of
   `charpoly A` times `det(Φ|_R)`.

The subspace `R` is the Fitting complement `range A^m` of `A`, for `m ≥ 1` with
`V = ker A^m ⊕ range A^m` (Mathlib's `LinearMap.eventually_isCompl_ker_pow_range_pow`).
`A`, `Φ` and `A Φ` all preserve `N = ker A^m` and `R`. On `N` both `A` and `A Φ` are nilpotent,
because `(A Φ)^m = A^m Φ^m` for commuting `A` and `Φ`. So both restrictions to `N` have
characteristic polynomial `t^(dim N)` (`IsNilpotent.charpoly_eq_X_pow_finrank`). On `R` the
restriction of `A` is injective. Hence `charpoly(A|_R)` has nonzero constant term, so
`d = dim N`. The restriction of `A Φ` to `R` is `A|_R Φ|_R`. Thus `charpoly(A Φ)` is
`t^(dim N)` times a polynomial whose constant term is `(-1)^(dim R) det(A|_R) det(Φ|_R)`. In
degrees `k < dim N` both coefficients in item 2 vanish. In degree `dim N`, the constant terms
are compared through `charpoly_coeff_zero_eq_sign_det`.

The theorem is used with `A = ad Z` on a Lie algebra and `Φ` a commuting perturbation. Its
coefficient in degree `k = rank` is then Harish-Chandra's discriminant `η`.
