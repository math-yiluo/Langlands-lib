# Extension of functions on `K` to the principal series

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesKExtension`.

By the Iwasawa decomposition `GL_n(F) = B K` (upper triangular Borel `B`, `K = O(n)` or `U(n)`),
a function of the principal series is determined by its restriction to `K`. Conversely, a
function on `K` extends to the principal series exactly when it transforms correctly under
`B ∩ K`, which is the group of diagonal matrices of `K`. The Library proves the smoothness and
`K`-finiteness of this extension for `K`-finite functions in the modules
`Langlands.Representation.Archimedean.PrincipalSeriesExtension` (`F = ℝ`) and
`Langlands.Representation.Archimedean.ComplexPrincipalSeriesExtension` (`F = ℂ`). This module
restates the result uniformly in `F` for arbitrary continuous characters.

## Main statements

- `KExtensionFor F`: for every `n`, all families `χ_l` (`l ∈ ℕ`) of continuous multiplicative
  functions `Fˣ → ℂ` with `χ_l(1) = 1`, and every continuous `φ : U_n(F) → ℂ` such that
  - the right translates `x ↦ φ(x k)`, `k ∈ U_n(F)`, span a finite-dimensional space, and
  - `φ(t κ) = principalSeriesCharacter F n χ a · φ(κ)` whenever `t ∈ U_n(F)` is the diagonal
    matrix `diag(a_1, …, a_n)`,

  there is `f ∈ kFiniteFunctions (principalSeries F n χ) (unitaryCompact F n)` with `f(κ) = φ(κ)`
  for all `κ ∈ U_n(F)`.
- `exists_eq_signUnit_mul`: a continuous multiplicative `η : ℝˣ → ℂ` with `η(1) = 1` satisfies
  `η(x) = η(sgn x) |x|^e` for some `e ∈ ℂ`.
- `kExtension_real : KExtensionFor ℝ`.
- `exists_eq_phaseUnit_mul`: a continuous multiplicative `η : ℂˣ → ℂ` with `η(1) = 1` satisfies
  `η(z) = η(z/|z|) (|z|²)^e` for some `e ∈ ℂ`.
- `kExtension_complex : KExtensionFor ℂ`.

## Proofs

`exists_eq_signUnit_mul`: by `exists_realCharacterParameters`,
`η(x) = (x/|x|)^p |x|^c`. Applied to `sgn x` (with `sgn x / |sgn x| = x/|x|` and `|sgn x| = 1`)
this gives `η(sgn x) = (x/|x|)^p`, so `e = c` works.

`exists_eq_phaseUnit_mul`: by `exists_complexCharacterParameters`,
`η(z) = (z/|z|)^w |z|^{2c}`. The phase `u = z/|z|` has `|u| = 1`, so `η(u) = (z/|z|)^w`, and
`|z|^{2c} = (|z|²)^c` (both are `exp(2c log|z|)`); `e = c` works.

`kExtension_real`: choose exponents `e_l` for the `χ_l`. The Library's
`PrincipalSeriesExtension.extension_mem_kFiniteFunctions` needs the covariance
`φ(signDiagonal(a) κ) = principalSeriesCharacter ℝ n χ (sgn a) · φ(κ)` for all `a ∈ (ℝˣ)ⁿ`;
`signDiagonal(a)` is the diagonal matrix of the signs `sgn a_i`, so this is the hypothesis for the
diagonal matrix with entries `sgn a_i`. The extension restricts to `φ` on `O(n)` by
`PrincipalSeriesExtension.extension_unitary`.

`kExtension_complex`: in the same way with `phaseMatrix(a) = diag(a_i/|a_i|)`,
`ComplexPrincipalSeriesExtension.extension_mem_kFiniteFunctions` and
`ComplexPrincipalSeriesExtension.extension_unitary`.
