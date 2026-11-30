# Cone shift equations for the complementary Bruhat sum

## Statement

Fix a standard parabolic family `fam` of `G`, standard indices `I` (inducing) and
`J` (target), standard Bruhat constant-term data `b` for this pair
(`StandardBruhatConstantTermData`), a subgroup `K` of `G(𝔸)` that is Iwasawa for
the minimal parabolic (`hKmin`; the cell integrals `b.intertwiningValue` and the
Bruhat summands `b.summand` are formed with this Iwasawa datum), a root
presentation `r` of the inducing parabolic, with respect to which regularity of a
parameter is measured (`r.IsRegularParameter`), and a homomorphism `j : T₀ ⟶ T` to
the maximal split torus. A cell `w` of `b` has a source index `b.sourceIndex w`,
below `I`, and a target index `b.targetIndex w`, below `J`;
`b.ProperSourceIndex` is the set of the cells whose source index is not `I`.

`ProperBruhatConeShiftStatement` has the following hypotheses.

- `j` is part of a Siegel algebraic setup (`IsSiegelAlgebraicSetup`), and the
  aperture `δ` is positive.
- `φ` is a function on `G(𝔸)`. `rem` is a family of functions on `G(𝔸)` indexed by
  the complex parameters of the inducing parabolic, and `D` is a set of such
  parameters containing every imaginary parameter. For each point `g` the scalar
  function `λ ↦ rem λ g` is meromorphic in linear coordinates with domain of
  holomorphy `D` (`IsMeromorphicInCoordinatesOn`); `D` is the same for all `g`.
- For each proper-source cell `w` there is one finite list `mu w` of `k w`
  normalized source parameters, which are complex parameters of the parabolic of
  `b.sourceIndex w`, and there is one degree bound `d` for all cells. The lists
  and the degree are fixed before the regular parameter varies: they do not
  depend on `λ`.
- Each `mu w i` has strictly negative relative simple-root coefficients
  (`HasNegativeRelativeExponentCoefficients I (b.sourceIndex w)`): the
  restriction of its real part to the split component of the source Levi is a
  combination, with strictly negative coefficients, of the simple roots of the
  inducing Levi omitted by the source Levi.
- There is `R` such that for every parameter `λ` regular with constant `R`:
  - `rem λ` is the sum of the Bruhat summands `b.summand w φ λ` over the
    proper-source cells `w`;
  - for every proper-source cell `w`, with target index `L = b.targetIndex w`,
    the cell integral `f = b.intertwiningValue w φ λ` is left invariant under the
    parabolic quotient subgroup of the parabolic of `L`
    (`IsLeftInvariantUnder`), its relative series for the target intersection is
    summable (`HasSummableRelativeSeries`), and `f` is a sum of `k w` functions
    `c i`, where `c i` has a polynomial orbit of degree at most `d` along the
    positive split component of the parabolic of `L` with the raw exponent
    `b.cellRawExponent w (mu w i) λ` (`HasPolynomialOrbit`). The raw exponent is
    the sum of the transported inducing parameter, the Weyl transport of
    `mu w i` to the parabolic of `L`, and the half-modulus parameter of that
    parabolic.

The conclusion: there are a rate `ε > 0` and an order `m` such that for every real
parameter `x` of the inducing parabolic the function `rem (i x)` satisfies
`HasConeShiftEquations` for the target `J` through the map `j`, with aperture `δ`,
rate `ε` and order `m`. The proof takes `m = n (d + 1)`, where `n` is the total
number of labels, the sum of the `k w` over the proper-source cells. The rate and
the order are the same for every imaginary parameter.

`HasConeShiftEquations` says that at every point of the positive torus `T₀` in the
cone of aperture `δ` for `J`, the function is annihilated by a translation
polynomial of degree `m` whose roots have norm at most the square root of the
Siegel modulus times \(e^{-\varepsilon \log|\alpha|}\), for every simple root
\(\alpha\) not in `J`. These equations and the root bound are defined for an
arbitrary homomorphism `j`. The proof uses the Siegel algebraic setup to identify
the norm of the target half-modulus character at the matching positive split point
with the square root of the Siegel modulus at the torus point.

## Proof

`parameterPower_nestedSplit_cellRawExponent` compares the character of a raw
exponent of the parabolic of `b.targetIndex w` at the lift of a positive split
point of the target parabolic with a character of the target parabolic: the
transported inducing parameter gives `b.targetWeylParameter w λ`, the Weyl
transport of the source parameter gives `b.targetSplitWeylParameter w μ`, and the
half modulus of the smaller parabolic at the lift equals the half modulus of the
target parabolic (`standardNestedHalfModulusCompatibility`).

`isTranslationPolynomialSolution_summand_of_innerOrbits` applies
`relativeSeriesTranslation` to one cell: the invariance, the summability and the
orbit expansion of the cell integral imply that the Bruhat summand of the cell is
annihilated, at every positive split point `a` of the target parabolic, by the
translation polynomial
\(\prod_i (X - a^{\,w\lambda + w\mu_i + \rho_Q})^{d+1}\), in which \(w\lambda\) and
\(w\mu_i\) denote the two transported labels and \(\rho_Q\) the half-modulus
parameter of the target parabolic.

`properBruhatConeShift` indexes the labels by the pairs of a proper-source cell
and an index of its list; `n` is their number. On the regular chamber the product
of the polynomials of all cells annihilates the sum `rem λ`
(`isTranslationPolynomialSolution_sum_prod`). For each label,
`exists_cone_coefficients_targetSplitWeylParameter`
(`AdelicBruhatConeExponents`) turns the strictly negative coefficients of the
source parameter into a coefficient vector on the simple roots not in `J`, with
nonpositive entries of which at least one is strictly negative; this vector does
not depend on the imaginary parameter. `siegelConeAffineShift`
(`AdelicSiegelConeAffineShift`), which uses the Siegel algebraic setup and the
positive aperture, continues the product equation from the regular chamber to the
imaginary parameters through `D` and bounds its roots there. It gives the rate `ε`
and the order `n (d + 1)`.

## Sources

- P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023)
  109107: the sum (4.2) over Bruhat cells, valid for generic parameters, §4.1,
  p. 16; (4.4), p. 17, which describes the normalized exponents of the remainder
  on the whole imaginary axis by holomorphy; the proofs of Lemmas 5.1 and 5.3,
  pp. 18–20, which use the negative real parts of these exponents on cones. The
  statement is the translation-equation form of (4.4): it takes the orbit
  expansions of the cell integrals, their signs and the holomorphy of the
  continued sum as hypotheses and does not prove them.
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated
  Eisenstein series*, in *On Certain L-Functions*, Clay Math. Proc. 13 (2011),
  (12)–(13), Lemma 6 and Corollary 2, pp. 321–323: the exponents of the terms with
  proper source intersection, which are the Weyl transports of the sum of a
  normalized exponent of the inducing form and the inducing parameter, and their
  signs.
