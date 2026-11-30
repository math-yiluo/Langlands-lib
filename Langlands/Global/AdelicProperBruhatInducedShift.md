# Cone shift equations from the proper inducing exponents

## Statement

Fix a standard parabolic family `fam` of `G`, standard indices `I` (inducing) and
`J` (target), standard Bruhat constant-term data `b` for this pair, a compact
subgroup `K` that is Iwasawa for the minimal parabolic, a matrix representation
`rho` of `G`, a root presentation `r` of the inducing parabolic, and a homomorphism
`j : T₀ ⟶ T` to the maximal split torus. `ProperBruhatInducedShiftStatement` has the
following hypotheses.

- The Library statements `AdelicAutomorphicExponentDecompositionStatement`
  (finite normalized exponent decomposition of automorphic forms) and
  `SquareIntegrableConstantTermExponentSignsStatement` (strict signs of the
  exponents of proper constant terms of square-integrable inducing forms).
- `K` is Iwasawa for the inducing parabolic, `K` is a maximal compact subgroup of
  `G(𝔸)`, and its trace on every standard Levi is maximal compact there.
- `rho` is a closed embedding.
- `j` is part of a Siegel algebraic setup (`IsSiegelAlgebraicSetup`).
- `φ` is a square-integrable inducing form on the inducing parabolic
  (`IsSquareIntegrableInducedForm`).
- `rem` is a family of functions on `G(𝔸)` indexed by the complex parameters of
  the inducing parabolic, and `D` is a set of such parameters containing every
  imaginary parameter. For each point `g` the scalar function `λ ↦ rem λ g` is
  meromorphic in linear coordinates with domain of holomorphy `D`
  (`IsMeromorphicInCoordinatesOn`; in particular `D` is open and dense and the
  function is holomorphic on `D`). The set `D` is the same for all `g`.
- There is `R` such that for every parameter `λ` that is regular with constant `R`
  (`r.IsRegularParameter`), `rem λ` equals the sum of the Bruhat summands
  `b.summand w φ λ` over the cells `w` whose source intersection is a proper
  subparabolic of the inducing parabolic (`b.ProperSourceIndex`).

The conclusion: for every aperture `δ > 0` there are a rate `ε > 0` and an order
`m`, both independent of the imaginary parameter, such that for every real
parameter `x` the function `rem (i x)` satisfies the cone shift equations
`HasConeShiftEquations` for the target `J` with aperture `δ`, rate `ε` and order
`m`.

The domain `D` cannot be dropped: agreement on the regular chamber determines a
meromorphic family only on its domain of holomorphy, and the conclusion concerns
its values at the imaginary parameters.

## Proof

`properBruhatInducedShift` treats each proper-source cell as follows. The constant
term of `φ` along the source intersection is automorphic and, by the first
hypothesis, has a finite normalized exponent decomposition. The zero components
are removed and the sign hypothesis is applied to the remaining ones. The
polynomial degrees are majorized over the finite set of cells and retained labels.
Adding the source half modulus relabels the same finite sum by raw exponents, to
which the polynomial expansion of the Bruhat piece integral
(`pieceIntegral_exponentExpansion`) applies; this is the private lemma
`exists_cellOrbits`. The integrability of the piece integral and the summability
of the target coset sum come from the standard Bruhat constant-term formula on a
common regular chamber. The raw target labels are the Weyl transports of the
normalized source labels plus the transported inducing parameter and the half
modulus of the target intersection (`cellRawExponent`).

These data are the hypotheses of `properBruhatConeShift`
(`AdelicProperBruhatConeShift`), which continues the product shift equation to the
imaginary parameters through `D` and bounds the normalized roots.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein
  series*, in *On Certain L-Functions*, Clay Math. Proc. 13 (2011), (12)–(13),
  Lemma 6 and Corollary 2, pp. 321–323: exponents of the cells with proper source
  intersection and their signs.
- P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023)
  109107: the sum (4.2) over Bruhat cells for generic parameters and the weak
  constant term (4.3), §4.1, p. 16, whose difference is the sum over the cells
  with proper source intersection; (4.4), p. 17, where holomorphy in a
  neighbourhood of the imaginary axis is used to describe the normalized
  exponents of this difference at all imaginary parameters; and the proofs of
  Lemmas 5.1 and 5.3, pp. 18–20, which use the exponents on cones.
