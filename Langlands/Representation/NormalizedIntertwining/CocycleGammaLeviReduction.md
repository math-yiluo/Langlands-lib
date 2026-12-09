# Gamma composition for square-integrable blocks from Levi local coefficients (proof)

This module proves `squareIntegrableGammaCompositionLeviReduction :
SquareIntegrableGammaCompositionLeviReductionStatement.{uF, uV}` (module
`CocycleGammaLevi`). Assume the pinned comparison of Levi-stabilized local coefficients
with gamma factors, `Shahidi.LeviPinnedLocalCoefficientGammaStatement`, at the universe
`max uF uV`. Then the two-block gamma composition
`SquareIntegrableTwoBlockGammaCompositionStatement` holds for irreducible admissible
essentially square-integrable blocks.

## Auxiliary results

- `exists_hasScalarCharacter_of_irreducible`: an irreducible admissible smooth
  representation of `GL_r(F)` has a central character. This is the admissible Schur lemma
  `admissibleSchur_centralCharacter`, restricted to the scalar matrices.
- `isPadicSymmetricGammaFactor_of_isBlockPairGammaFactor`: for generic blocks `A` and `D`
  of positive ranks, a certified pair gamma factor `IsBlockPairGammaFactor` of
  `(A, D̃)` is the symmetric gamma factor `IsPadicSymmetricGammaFactor` of
  `(A, D̃)`. The certificate is `IsLanglandsPairGammaFactor`: an epsilon factor and the
  L-polynomials of the pair and of the contragredient pair, the latter read with the
  character `ψ(-x)`. The L-polynomial of the contragredient pair is moved to `ψ` by
  `isPadicSymmetricLPolynomial_characterChange`, which changes the character by `-1`.
  Then `isPadicSymmetricGammaFactor_of_langlandsFactors` with the epsilon comparison
  `genericLanglandsPairEpsilonFactorComparison` identifies the gamma expression with the
  symmetric gamma factor.

## Proof of the main theorem

Write the ranks as `m + 1`, `n + 1` and the blocks as `twoBlockFactors π₀ π₁`. The blocks
are generic (`essentiallySquareIntegrable_isGeneric`) and have central characters `ω₀`,
`ω₁`. The hypothesis, applied to `(π₀, π₁, ω₁)` and to `(π₁, π₀, ω₀)`, gives local
coefficients `C₁ = ω₁(-1)^(m+1) G₁'` and `C₂ = ω₀(-1)^(n+1) G₂'`. Here `G₁'` and `G₂'` are the
symmetric gamma factors of `(π₀, π̃₁)` and `(π₁, π̃₀)`. The certified factors `G₁`, `G₂` of
`GammaCompositionFor` are symmetric gamma factors of the same pairs, so
`G₁' = G₁` and `G₂' = G₂` by `IsPadicSymmetricGammaFactor.unique`. The presentations of
`GammaCompositionFor` use the self-dual measure `ν`, and the local coefficients use its
product measures. Then `leviOppositeComposition_of_essentiallySquareIntegrable` (module
`CocycleLeviSide`) gives the open set and the composition identity.

## Source

F. Shahidi, *Fourier transforms of intertwining operators and Plancherel measures for
GL(n)*, Amer. J. Math. 106 (1984), 67–111 (`shahidi-1984-fourier`): Section 6, printed page
106, and the proof of Theorem 6.1, display (6.1.1), printed page 107, stated there for
irreducible unitary non-degenerate representations with the measures normalized as in
Theorem 5.1. The argument follows the source: the two local coefficients invert the
composition of the opposite operators, and each is a gamma factor up to a
central-character sign. Here the comparison with gamma factors is the hypothesis, with the
product measures of the self-dual `ν` on both sides, so no change of measure enters. The
blocks are essentially square-integrable and need not be unitary; their real determinant
twists only move the strip of irreducibility.

In Shahidi's formula the intertwining operators (0.1), printed page 72, are defined with the
unsigned Weyl representative `w_{m,n}`, whereas the intertwiners of the Library use the
signed lift of the block transposition. The formal proof inserts the resulting signs in
`signedIntertwiningIntegral_to_shahidi` (module `CocycleShahidiIntegral`): on the balanced
line the signed intertwiner of `(π₀, π₁)` is Shahidi's unsigned integral multiplied by
`ω₀(-1)^(-(n+1))`, and for the exchanged pair by `ω₁(-1)^(-(m+1))`. These factors stay in
the coefficient relations of `CocycleLeviContinuation` and in the scalar of
`leviOppositeCompositionIsScalar` (module `CocycleLeviScalar`), which is the product of the
two local coefficient values each multiplied by its factor. They cancel in
`leviOppositeComposition_of_essentiallySquareIntegrable` (module `CocycleLeviSide`) against
the signs `ω₁(-1)^(m+1)` and `ω₀(-1)^(n+1)` of the hypothesis `C₁ = ω₁(-1)^(m+1) G₁`,
`C₂ = ω₀(-1)^(n+1) G₂`, leaving the product `G₂(q^{-(s₁-s₀)}) G₁(q^{-(s₀-s₁)})` of the two
gamma factor values.
