# Cancellation of a linear root sum on regular powers

`kpLinearRootTraceCancellation` proves `KPLinearRootTraceCancellation`.
Use a nonarchimedean local field of characteristic zero containing a primitive
`n`-th root of unity with `n > 0`, and the Steinberg family with central kernel,
coefficient maps taking defects to the inverse of `H`, where `H` is the
Hilbert pairing or its inverse. Use parameter zero followed by the determinant
twist of parameter `c` and fix a faithful coefficient character. For any rank,
let `τ` be smooth with scalar character `χ`. If `x ^ n` is regular semisimple
and `kpLinearRootTrace` of `τ` at `x` is nonzero, then `χ` kills `μ_n(F)`.

This extends the cancellation used in J. Zou, *Local metaplectic correspondence
and applications*, §3.3, Lemma 3.13 and its proof, pp. 15–16, with (3.2)
on p. 9 (`zou-2023-local-metaplectic-correspondence`, SHA-256
`5f32bb9251dba0101fcdde81f49e265924e6993c30a9c69f578c33768918e69a`).
The extension uses the scalar action on the whole fibre and requires neither
ellipticity nor irreducibility. The character is extended by zero as in
`kpLinearCharacter`.

1. `kpLinearCharacter_eq` uses uniqueness of a local distribution character
   value. `kpLinearCharacter_scalar_mul` translates a value using the scalar
   action. If no value exists, translation back by the inverse scalar rules
   out a value at the translated point.
2. `kpStar_scalar_root` uses the diagonal law for the twisted cocycle. In odd
   degree the power calculation gives scalar covariance. In even degree
   `kpStarSignScalarLaw_of_regular_pow` supplies the extra sign formula for
   covariance. In both cases the remaining factor is the section at the
   scalar power, which is the identity for a root of unity.
3. Multiplication by `z ∈ μ_n(F)` permutes the group and preserves the
   condition `t ^ n = x ^ n`. On that fibre the star ratio and the Weyl
   discriminant are unchanged. The summand acquires the factor `χ z`.
   Reindexing the `finsum` therefore shows that `χ z` fixes the sum.
   Nonvanishing allows cancellation in the complex numbers.
