# The Rankin–Selberg normalizing factor of the intertwining operators of `GL_N(ℝ)` and `GL_N(ℂ)`

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1, printed p. 607:
  `r(σ, π, s) = ∏_{(i,j) ∈ inv(σ)} L(s_i - s_j, π_i × π̃_j)
  (L(1 + s_i - s_j, π_i × π̃_j) ε(s_i - s_j, π_i × π̃_j, ψ))⁻¹`,
  with `inv(σ) = {(i, j) : i < j, σ(i) > σ(j)}` and `π̃_j` the contragredient of `π_j`. For
  archimedean `F` the `L`- and `ε`-factors are those defined through the Langlands
  parametrization by representations of the Weil group (MW refer to [Sh3]). MW then put
  `N(σ, π, s) = r(σ, π, s)⁻¹ M(σ, π, s)`.
- MW §I.3, printed pp. 610–611, the parameter `t` of a discrete series `δ` of `GL_N(F)`,
  `F` archimedean. If `N ≠ 1`, then `F = ℝ`, `N = 2`, and `t = r/2` for the Harish-Chandra
  parameter `r` of `δ`. If `N = 1`, `δ` is a unitary character: `x ↦ |x|^{iα} sign(x)^ε`
  with `t = 0` for `F = ℝ`, and `z ↦ (z z̄)^{iα} (z / z̄)^ε` with `ε ∈ ½ℤ` and `t = ε` for
  `F = ℂ`.
- F. Shahidi, *Local coefficients as Artin factors for real groups*, Duke Math. J. 52
  (1985), 973–1007, MW's [Sh3], cited by MW at p. 607 for the archimedean factors of the
  Langlands parameters.
- A. W. Knapp, *Local Langlands correspondence: the archimedean case*, in *Motives*, Proc.
  Sympos. Pure Math. 55, Part 2 (1994), 393–410: the Langlands classification (Theorem 1,
  printed p. 400), the irreducible representations of the Weil group of `ℝ` ((3.1)–(3.3),
  pp. 401–402), the correspondence for `GL_n(ℝ)` ((3.4)–(3.5), Theorem 2, p. 403) and for
  `GL_n(ℂ)` (Theorems 4–5, pp. 405–406).

## The archimedean data

`ParameterSystem F` bundles the archimedean Langlands data of `GL_n(F)` used to state MW's
normalization uniformly for `F = ℝ` and `F = ℂ`:

- `Param`, the blocks of Langlands parameters; `dual`, the contragredient of a block;
  `exponentRe`, the real part of the exponent `t` by which `|·|^t` enters a block;
- `IsParameter b ds`, the relation "the list of blocks `ds` is a Langlands parameter of the
  block `b`";
- `pairL xs ys`, the pair `L`-factor `L(s, φ ⊗ φ')` of the sums `φ`, `φ'` of the blocks
  `xs`, `ys`, given as the reciprocal of an entire function (the Library's
  `ReciprocalEntire`);
- `pairEpsilon xs ys a s`, the pair factor `ε(s, φ ⊗ φ', ψ_a)` for the additive character
  `ψ_a` indexed by `a ∈ Fˣ`, with the Haar measure self-dual for `ψ_a`;
- `selfDualMeasure a`, that Haar measure on `F`;
- `IsDiscrete x` and `discreteParameter x`: the block `x` is the parameter of one of MW's
  discrete series (§I.3), and MW's parameter `t` of that discrete series;
- `IsGeneric b`, the `(𝔤, K)`-module of the block `b` is generic;
- `IsUnitarizable b`, the `(𝔤, K)`-module of the block `b` is unitarizable.

`realParameterSystem` is built from the Library's real data:

- `Param = RealBlock`: characters of `ℝ^×` and Weil-group inductions of characters of `ℂ^×`.
  The contragredient is `RealLocalJacquet.dualBlock`, which inverts the inducing character,
  and `exponentRe` is `realBlockExponent`.
- `IsParameter b ds` is `IsRealLanglandsParameter b ds`: the blocks `ds` have total rank
  `n` (`realRank`) and are in Langlands order (`IsRealLanglandsOrdered`), every induced
  block `RealBlock.induced d` in `ds` has positive weight `0 < d.weight`, and some nonzero
  map `B` from the `K`-finite functions of the Library's standard module
  `realStandardModule n ds` to the `(𝔤, K)`-module of `b` satisfies
  `IsRealStandardIntertwiner`. Apart from the weight condition this is the relation that
  the Library's `RealLanglandsQuotientStatement` asserts for every irreducible admissible
  `(𝔤, K)`-module.

  The weight condition makes the list canonical. The Weil-group inductions of the
  characters `(z / |z|)^m |z|^{2t}` and `(z / |z|)^{-m} |z|^{2t}` of `ℂ^×` are isomorphic,
  and for `m = 0` the induction is the sum of the two characters `|x|^t` and
  `sgn(x) |x|^t` of `ℝ^×` (Knapp, (3.1)–(3.3)). Without the condition a block could
  therefore have several parameter lists with different blocks: one with an induced block
  of weight `m`, one with weight `-m`, and, for weight `0`, one with the two characters in
  its place. With it, the blocks of `ds` are the irreducible representations of the Weil
  group of `ℝ`, each written in exactly one way: characters of `ℝ^×` and inductions with
  `m > 0`.
- `pairL` is `realPairLFactor`, and `pairEpsilon xs ys a` is
  `realPairEpsilon xs ys a (|a|^{1/2})`. This is the factor for the character
  `ψ_a = realScaledCharacter a` (`x ↦ ψ_0(a x)` for the Library's standard character
  `ψ_0`) and the measure `|a|^{1/2} dx`. That measure is `selfDualMeasure a`, the Library's
  `realSelfDualMeasure a`, self-dual for `ψ_a`. Every nontrivial unitary character of
  `ℝ` is some `ψ_a`.
- The discrete blocks are those with `IsRealUnitaryDiscreteBlock`: unitary characters of
  `ℝ^×`, and inductions of `(z / |z|)^m |z|^{2iα}` with `m > 0`, the parameters of the
  discrete series of `GL_2(ℝ)` with Harish-Chandra parameter `m`.
  `realDiscreteParameter` is `0` on characters and `m / 2` on these inductions, MW's `t`.
- Genericity is the Library's `IsRealGenericGKModule`, and unitarizability its
  `IsRealUnitarizableGKModule`: a positive definite Hermitian form invariant under `O(n)`
  and skew under every `X ∈ 𝔤𝔩_n(ℝ)`.

`complexParameterSystem` is built from the Library's complex data:

- `Param = ComplexCharacterData`: characters `z ↦ (z / ‖z‖)^l ‖z‖^{2t}` of `ℂ^×`. The
  contragredient is `ComplexCharacterData.inverse`, and `exponentRe` is `Re t`.
- `IsParameter b ds` is `IsComplexLanglandsParameter b ds`: `n` characters in Langlands
  order (`IsComplexLanglandsOrdered`), and some nonzero map from the `K`-finite functions
  of `complexStandardModule n ds` to the `(𝔤, K)`-module of `b` satisfies
  `IsComplexStandardIntertwining`. This is the relation of the Library's
  `ComplexLanglandsQuotientStatement`.
- `pairL` is `complexPairLFactor`, and `pairEpsilon xs ys a` is
  `complexPairEpsilon xs ys a |a|`, the factor for `ψ_a = complexScaledCharacter a` and
  the measure `complexSelfDualMeasure a`.
- The discrete blocks are the unitary characters (`Re t = 0`), and the parameter is
  `l / 2`. Since `(z / ‖z‖)^l = (z / z̄)^{l/2}`, this is MW's `ε`.
- Genericity is the Library's `IsComplexGenericGKModule`, and unitarizability its
  `IsComplexUnitarizableGKModule`: a positive definite Hermitian form invariant under
  `U(n)` and skew under every `X ∈ 𝔤𝔩_n(ℂ)`, regarded as a real Lie algebra.

## Definitions

For a `ParameterSystem F` called `S`:

- `IsBlockParameters S π ds`: `ds i` is a Langlands parameter of `π_i` for every block.
- `IsTemperedBlock S b`: `b` has a Langlands parameter all of whose blocks have exponent of
  real part `0`. This is temperedness read off the Langlands parameter.
- `IsDiscreteSeriesBlock S b t`: the Langlands parameter of `b` can be taken to be a single
  discrete block `x`, with `discreteParameter x = t`. So `b` is one of MW's discrete series
  (a unitary character of `GL_1(F)` or a discrete series of `GL_2(ℝ)`) and `t` is its
  parameter.
- `normalizingNumerator S σ ds s` is `∏_{(i,j) ∈ inv(σ)} L(1 + s_i - s_j, π_i × π̃_j)⁻¹`,
  the product of the entire functions `(pairL (ds i) (dual (ds j))).denominator` at
  `1 + s_i - s_j`, where `dual` is applied blockwise to `ds j` (the parameter of `π̃_j`).
- `normalizingDenominator S σ ds a s` is
  `∏_{(i,j) ∈ inv(σ)} L(s_i - s_j, π_i × π̃_j)⁻¹ ε(s_i - s_j, π_i × π̃_j, ψ_a)`.
  Both are entire in `s`, and `r(σ, π, s)` is their quotient
  `normalizingNumerator / normalizingDenominator`, since
  `r = L(s) / (L(1 + s) ε(s)) = L(1 + s)⁻¹ / (L(s)⁻¹ ε(s))` factor by factor.
- `IsNormalizingFactorValue S σ π a s z`: for Langlands parameters `ds` of the blocks, some
  function `g` analytic at `s` satisfies
  `g · normalizingDenominator = normalizingNumerator` near `s`, and `z = g(s)`. So
  `r(σ, π, ·)` is holomorphic at `s` with value `z`.
  `IsNormalizingFactorHolomorphicAt S σ π a s` says that such a `z` exists.

`inv(σ)` is the Library's `permutationInversions`.

## Remarks

- The factors depend on `π` only through the chosen Langlands parameters `ds`. The
  Library's pair `L`-factors and `ε`-factors do not depend on the order of the blocks
  (`realPairLFactor_perm`, `realPairEpsilon_perm`, `complexPairLFactor_perm` and
  `complexPairEpsilon_perm` in the module `Langlands.LocalFactor.ArchimedeanPairFactor`).
  For an irreducible admissible block `b`, the standard module of a list `ds` with
  `IsParameter b ds` has `b` as its Langlands quotient, and by the Langlands
  classification (Knapp, Theorem 1 and (3.4)–(3.5) for `ℝ`, Theorems 4–5 for `ℂ`) the
  Langlands quotient determines the multiset of irreducible Weil-group representations
  given by the blocks. For `F = ℂ` each character is written in one way, and for `F = ℝ`
  the weight condition above makes each block written in one way. So such a list is unique
  up to the order of its blocks, and the factors do not depend on the choice. This module
  does not prove this.
- This module states definitions only. It proves nothing about the factors.
