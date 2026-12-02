# Exponents at a point of holomorphy from a regular expansion

`Langlands.Global.polynomialOrbitRegularContinuation` proves
`PolynomialOrbitRegularContinuationStatement`. It abstracts the continuation of the
exponent multiset in Lapid 2011, §6, after (13) on p. 322.
[Statement](AdelicEisensteinConstantTermPartsPremises.md)

Let `Φ(λ)` be a family of functions on `G(𝔸)`, meromorphic pointwise in
`λ ∈ 𝔞_{P,ℂ}^*` with domain of holomorphy `DΦ`. On the `R₀`-regular region, `Φ(λ)` is a sum
of `m` polynomial orbits along the positive split component `𝔄_R` of `R = P_S`, each of degree
at most `n` and with exponent `L_k λ + c_k`. At `λ₀ ∈ DΦ`, suppose
`Φ(λ₀) = ∑_{κ ∈ es} h κ` with `HasUnnormalizedExponent` at `κ` for each `h κ`. The resulting
expansion has exponents among the values `μ_k = L_k λ₀ + c_k` and degree bounds `d_j` with
`∑_j (d_j + 1) ≤ m (n + 1)`.

## Lean proof

Write `T_a` for raw left translation by `a ∈ 𝔄_R`. For each tuple `a : Fin m → 𝔄_R`, the
operator `splitShiftProduct` is the image under `shiftAlgHom` of the product of the shift
factors in the commutative group algebra. With the affine character values as roots it acts as
`∏_k (T_{a_k} − a_k^(L_k λ + c_k))^(n+1)`.
[Split component shifts](AdelicSplitComponentShifts.md)

1. **Vanishing at `λ₀`.** Fix a tuple of shifts. For a regular `λ`,
   `shiftAlgHom_factor_eq_zero` kills the `k`-th summand by its `k`-th factor. The product
   kills the whole sum by `shiftAlgHom_prod_eq_zero` and linearity. In the finite complex
   linear chart from `Module.finBasis`, the regular region is open and nonempty. The roots
   are entire by `differentiable_parameterPower_affine`, hence meromorphic on the common
   chart domain of `Φ`. The theorem `splitShiftProduct_eq_zero_of_meromorphic` applies
   the scalar identity theorem at each adelic point and gives vanishing at `λ₀`.
   [Continuation of shift equations](AdelicWeakConstantTermShiftContinuation.md)

2. **Isolating a summand.** Fix `κ ∈ es` and an arbitrary `y ∈ 𝔄_R`. Set `t(κ)` to the number
   of labels with `μ_k = κ`. The lemma `exists_positiveSplitComponent_parameterPower_ne`
   gives `b ∈ 𝔄_R` with `b^μ_k ≠ b^κ` for all `μ_k ≠ κ`. Take `a_k = y` when `μ_k = κ`
   and `a_k = b` on the other indices. The product operator preserves the unnormalized
   exponents by `HasUnnormalizedExponent.shiftAlgHom`. Its value on the sum at `λ₀` is zero,
   so independence in `eq_zero_of_sum_eq_zero_of_hasUnnormalizedExponent` makes its value
   on `h κ` zero.
   [Character separation](AdelicWeakConstantTermComponentExtraction.md),
   [Exponent directness](AdelicLeadingExponentDirectness.md)

3. **Order of the difference.** Split the product into the two sets of indices. The product
   over `μ_k = κ` preserves the orbit exponent `κ`. On the resulting function, the remaining
   factors are injective by `eq_zero_of_shiftAlgHom_prod_eq_zero` because their roots differ
   from `b^κ`. The product over `μ_k = κ` therefore kills `h κ`. Every factor in this product
   is the same power of the difference `T_y − y^κ`. This gives
   `(T_y − y^κ)^((n + 1) t(κ)) (h κ) = 0` for every `y`.

4. **Support and degree.** If `t(κ) = 0`, the difference operator raised to power zero is the
   identity, so `h κ = 0`. If `t(κ) > 0`, then
   `hasPolynomialOrbit_of_exponentDifference_pow_apply_eq_zero` bounds the degree of the
   orbit of `h κ` by `(n + 1) t(κ) − 1`.
   [Degree bound from forward differences](AdelicPolynomialOrbitContinuation.md)

5. **Multiplicity.** Filter `es` to the exponents attained by a label and reindex it by
   `Fin` using `Finset.equivFin`. The omitted summands vanish. The sum of the retained degree
   bounds plus one is `(n + 1)` times the sum of the sizes of the corresponding fibres of
   `k ↦ μ_k`. These fibres are disjoint subsets of `Fin m`, so
   `Finset.sum_card_fiberwise_eq_card_filter` gives the bound `m (n + 1)`.

## Source conventions

Lapid counts `deg Q + 1` copies of an exponent with polynomial `Q` in (1), p. 311. The
coefficient in that expansion transforms by the half modulus. Here the raw orbit exponent
includes that half-modulus parameter. For a fixed parabolic the common shift of the exponents
preserves their equalities and leaves the polynomial degrees unchanged. The continuation of
(13) supplies the source for the support and multiplicity comparison, and Corollary 2 on
p. 323 uses the multiset convention for the size bound.

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
in *On Certain L-Functions*, Clay Math. Proc. 13 (2011), pp. 309–331. The registered source is
`lapid-2011-asymptotic-inner-product-truncated-eisenstein`. The cited printed pp. 311 and
322–323 are pp. 320 and 331–332 of the volume PDF.
