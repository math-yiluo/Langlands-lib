# Holomorphic functions on Kummer coverings of open sets of `ι → ℂ`

The module `Langlands.Analysis.SeveralComplex.KummerDecomposition` proves that, for exponents
`m : ι → ℕ` with every `m i ≥ 1` on a finite index type `ι`, every holomorphic function `φ` on
the preimage of an open set `Ω ⊆ ι → ℂ` under the Kummer map
`kummerMap m w = (w i ^ m i)ᵢ` can be written as

`φ w = ∑_{b i < m i} (∏ i, w i ^ b i) * h b (kummerMap m w)`

with every `h b` holomorphic on `Ω`, and that the coefficients are determined by `φ`. In other
words, holomorphic functions on the Kummer covering form a free module over the holomorphic
functions on `Ω`, with the monomials `∏ i, w i ^ b i`, `b i < m i`, as a basis. Holomorphic means
`DifferentiableOn ℂ` on an open set.

This is the local computation behind the extension of finite coverings across a normal
crossings boundary in SGA 1, Exposé XII (arXiv:math/0206203v2), proof of Théorème 5.1, step c)
(printed p. 253): near a boundary point the covering is dominated by a Kummer covering
`w ↦ (w i ^ N)` in the boundary coordinates. SGA 1 does not state the decomposition; it is the
classical decomposition of a function into isotypic components for the action of the roots of
unity `(μ_{m i})ᵢ`, combined with division by powers of the coordinates and descent of
invariant functions along `w ↦ w ^ N`.

## Main definitions

- `unitRoot N = exp (2πi / N)`, a primitive `N`-th root of unity for `N ≠ 0`.
- `coordMul i c w` multiplies the coordinate `i` of `w` by `c`; `coordPow i N w` replaces it by
  its `N`-th power.
- `isotypic i N b φ w = N⁻¹ * ∑_{k < N} (ζ ^ (k b))⁻¹ * φ (coordMul i (ζ ^ k) w)` with
  `ζ = unitRoot N`, the component of `φ` on which multiplication of the coordinate `i` by `ζ`
  acts by `ζ ^ b`.
- `kummerMap m w = (w i ^ m i)ᵢ`, `monomial b w = ∏ i, w i ^ b i`, and `exponents m`, the finite
  set of `b : ι → ℕ` with `b i < m i` for all `i`.
- `rootsMul m k w = (unitRoot (m i) ^ k i * w i)ᵢ`, the action of the roots of unity.
- `restrictExponents m T`, equal to `m` on the finite set `T` and to `1` off `T`; it is used for
  the induction over the coordinates.

## Main results

- `sum_isotypic`: for `N ≠ 0`, `φ` is the sum of its components `isotypic i N b φ`, `b < N`.
- `isotypic_coordMul`: `isotypic i N b φ (coordMul i ζ w) = ζ ^ b * isotypic i N b φ w`.
- `differentiableOn_isotypic`: the components of a holomorphic function on an open set stable
  under the multiplications `coordMul i (ζ ^ k)` are holomorphic there.
- `exists_pow_mul_of_equivariant`: a one-variable analytic germ `g` at `0` with
  `g (ζ u) = ζ ^ b g u` near `0`, for `b < N`, is `u ^ b` times an analytic germ.
- `exists_differentiableOn_pow_mul` (division): if `φ` is holomorphic on an open `U` and
  `φ (coordMul i ζ w) = ζ ^ b φ w` for `w ∈ U`, with `b < N`, then `φ w = w i ^ b * ϑ w` on `U`
  for a function `ϑ` holomorphic on `U`.
- `exists_differentiableOn_comp_coordPow` (descent): for `N ≠ 0`, a function holomorphic on
  `coordPow i N ⁻¹' Ω` and invariant under `coordMul i ζ` there is `h ∘ coordPow i N` there,
  for a function `h` holomorphic on `Ω`.
- `exists_sum_pow_mul_comp_coordPow`: for `N ≠ 0`, a function holomorphic on
  `coordPow i N ⁻¹' Ω` is `∑_{b < N} w i ^ b * h b (coordPow i N w)` there, with `h b`
  holomorphic on `Ω`.
- `exists_sum_monomial_mul_comp_kummerMap`: for `m i ≠ 0` for all `i`, a function holomorphic
  on `kummerMap m ⁻¹' Ω` is `∑_{b ∈ exponents m} monomial b w * h b (kummerMap m w)` there,
  with `h b` holomorphic on `Ω`. The intermediate statement
  `exists_sum_monomial_mul_comp_restrict` is the same for `restrictExponents m T`.
- `sum_exponents_char`: orthogonality of the characters of `∏ i, ℤ/(m i)`: for `b, b₀` in
  `exponents m`, `∑_{k ∈ exponents m} ∏ i, (ζ_i ^ b i * (ζ_i ^ b₀ i)⁻¹) ^ k i` is `∏ i, m i` if
  `b = b₀` and `0` otherwise, where `ζ_i = unitRoot (m i)`.
- `eq_zero_of_sum_monomial_rootsMul` (uniqueness): if `w i ≠ 0` whenever `m i > 1`, and
  `∑_{b ∈ exponents m} monomial b (rootsMul m k w) * c b = 0` for every `k ∈ exponents m`,
  then `c b = 0` for every `b ∈ exponents m`. Since `kummerMap m (rootsMul m k w) =
  kummerMap m w` (`kummerMap_rootsMul`), this gives the uniqueness of the coefficients
  `h b (kummerMap m w)` at such points.
- `exists_rootsMul_of_kummerMap_eq`: for `m i ≠ 0`, two points with the same image under the
  Kummer map differ by `rootsMul m k` for some `k ∈ exponents m`.

Auxiliary results: `isPrimitiveRoot_unitRoot`, `unitRoot_pow_self`, `unitRoot_ne_zero`,
`unitRoot_pow_inj`, `geom_sum_of_pow_eq_one` (the sum `∑_{b < N} x ^ b` of an `N`-th root of
unity `x` is `N` if `x = 1` and `0` otherwise), `exists_unitRoot_pow_mul` (two complex numbers
with the same `N`-th power, the second nonzero, differ by a factor `unitRoot N ^ k` with
`k < N`), the calculus facts `differentiableAt_update_comp`, `continuousAt_update_comp`,
`differentiableAt_update`, `differentiable_coordMul`, `differentiable_coordPow`,
`continuous_coordPow`, `continuous_kummerMap`, the identities `coordMul_coordMul`,
`coordMul_one`, `coordPow_coordMul`, `coordMul_of_eq_zero`, `coordPow_coordMul_unitRoot_pow`,
`coordPow_update`, `invariant_unitRoot_pow`, `mem_exponents`, `exponents_one`,
`monomial_rootsMul`, `monomial_update`, `monomial_coordPow`,
`kummerMap_restrictExponents_insert`, the metric fact `update_mem_closedBall`, and
`eqOn_of_coord_ne_zero`: two functions continuous on an open set that agree off the hyperplane
`{w i = 0}` agree on the whole set.

## Proofs

**Isotypic components.** `sum_isotypic` exchanges the two sums; for fixed `k < N` the inner sum
is a geometric sum of `(ζ ^ k)⁻¹`, which is `N` for `k = 0` and `0` otherwise because `ζ` is a
primitive `N`-th root of unity. `isotypic_coordMul` shifts the summation index by one, using
`ζ ^ N = 1` to identify the terms `k = N` and `k = 0`.

**One-variable germs.** In `exists_pow_mul_of_equivariant`, if `g` is not identically zero near
`0`, it is `u ^ n` times an analytic germ `h` with `h 0 ≠ 0`. Comparing `g (ζ u) = ζ ^ b g u`
with this factorisation gives `ζ ^ n h (ζ u) = ζ ^ b h u` for `u ≠ 0` near `0`, and letting
`u → 0` gives `ζ ^ n = ζ ^ b`. Hence `n ≡ b (mod N)`, so `n ≥ b`, and `g = u ^ b (u ^ (n - b) h)`.

**Division.** Let `ϑ₀ w = φ w / w i ^ b`, holomorphic on `U ∩ {w i ≠ 0}`. It is bounded near
every point `p ∈ U`: near a point with `p i ≠ 0` by continuity. Near a point with `p i = 0`,
choose `r > 0` with the closed ball of radius `r` around `p` (sup norm) inside `U`, and a bound
`M` for `|φ|` on that compact ball. For `q` within `r` of `p` with `q i ≠ 0`, the function
`g u = φ (update q i u)` is holomorphic for `|u| ≤ r` and satisfies `g (ζ u) = ζ ^ b g u`. By the
one-variable statement `g u / u ^ b` extends holomorphically across `u = 0`; the maximum modulus
principle on the disc `|u| < r` (`Complex.norm_le_of_forall_mem_frontier_norm_le`) bounds it by
`M / r ^ b`, and at `u = q i` it equals `ϑ₀ q`. The Riemann extension theorem across the
hyperplane `{w i = 0}` (`exists_differentiableOn_extension_of_ne_zero`, module
`Langlands.Analysis.SeveralComplex.HyperplaneRiemannExtension`) extends `ϑ₀` to a function `ϑ`
holomorphic on `U`, and `φ = w i ^ b * ϑ` holds on `U` because both sides are continuous and
agree off the hyperplane (`eqOn_of_coord_ne_zero`).

**Descent.** Define `h₀ z = ϑ (update z i (z i ^ (1/N)))` with the principal branch of the
complex power. Any two `N`-th roots of `z i ≠ 0` differ by a power of `ζ`, so by invariance
`ϑ (update z i u) = h₀ z` for every `u` with `u ^ N = z i`. Near a point `z₀` with `z₀ i ≠ 0`
the branch `σ x = (z₀ i) ^ (1/N) * (x / z₀ i) ^ (1/N)` is holomorphic (since `x / z₀ i` stays
near `1`) and satisfies `σ x ^ N = x`, so `h₀` agrees near `z₀` with the holomorphic function
`z ↦ ϑ (update z i (σ (z i)))`. Near a point with `p i = 0`, `h₀` is continuous at `p` because
`x ↦ x ^ (1/N)` is continuous at `0`, hence bounded. The Riemann extension theorem gives `h`
holomorphic on `Ω` equal to `h₀` off `{z i = 0}`, and `ϑ = h ∘ coordPow i N` on
`coordPow i N ⁻¹' Ω` by continuity and density as before.

**One coordinate.** Decompose `φ` into its components `isotypic i N b φ`, `b < N`; the
preimage `coordPow i N ⁻¹' Ω` is stable under the multiplications by powers of `ζ`. Division
writes each component as `w i ^ b * ϑ_b`; then `ϑ_b` is invariant under `coordMul i ζ` off the
hyperplane by cancelling `ζ ^ b w i ^ b`, hence everywhere by continuity, and descent writes
`ϑ_b = h_b ∘ coordPow i N`.

**All coordinates.** `exists_sum_monomial_mul_comp_restrict` is proved by induction on `T`. For
`T = ∅` the Kummer map is the identity and `exponents` is `{0}`. Passing from `T` to
`insert j T` with `j ∉ T`, the Kummer map factors as `kummerMap (restrictExponents m T) ∘
coordPow j (m j)`. The one-coordinate decomposition and the induction hypothesis applied to each
coefficient give a double sum over `c < m j` and `b' ∈ exponents (restrictExponents m T)`, where
`b' j = 0`; the bijection `(c, b') ↦ update b' j c` onto `exponents (restrictExponents m
(insert j T))`, with `monomial (update b' j c) w = w j ^ c * monomial b' w`, turns it into the
single sum. The case `T = univ` is `exists_sum_monomial_mul_comp_kummerMap`.

**Uniqueness.** `monomial b (rootsMul m k w) = (∏ i, (ζ_i ^ b i) ^ k i) * monomial b w`.
Multiplying the `k`-th relation by `∏ i, ((ζ_i ^ b₀ i)⁻¹) ^ k i` and summing over `k`, character
orthogonality (`sum_exponents_char`, from `Finset.prod_univ_sum` and the geometric sums) leaves
`(∏ i, m i) * monomial b₀ w * c b₀ = 0`. Both `∏ i, m i` and `monomial b₀ w` are nonzero, the
latter because `b₀ i > 0` forces `m i > 1` and hence `w i ≠ 0`.

**Fibres.** In `exists_rootsMul_of_kummerMap_eq`, for each `i`, either `w i = 0` and then
`w' i = 0`, or `w' i = ζ_i ^ k * w i` with `k < m i` by `exists_unitRoot_pow_mul`.
