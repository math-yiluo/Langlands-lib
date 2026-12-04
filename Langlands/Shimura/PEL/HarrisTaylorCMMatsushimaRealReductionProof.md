# Reduction of the Harris cohomology to the distinguished special unitary factor

`cmHarrisMatsushimaRealReduction` proves
`CMHarrisMatsushimaRealReductionStatement`.

As for `cmHarrisRegularCoefficientFactor`, the statement's parameters do
not include the unused section instances `[IsCMField F]`,
`[IsScalarTower ℚ F A]`, `[Module.Finite ℚ A]` and `[Module.Finite K W]`.
The exact theorem omits them and derives finite dimension of `W` from
absolute irreducibility by `AlgebraicRepresentation.finite_of_isIrreducible`,
then applies `cmHarrisMatsushimaRealReduction_of_finite`. The module writes
out the rank-condition instance in its `[IsQuadraticExtension E F]`
parameter (through `EuclideanDomain.toNontrivial`), so that the theorem's
parameter is literally the one of the statement; with this module's imports,
instance search would otherwise produce a different proof term of the same
rank condition.

The main argument:

The Harris real group and its distinguished special unitary subgroup
provide the compact and Lie inclusions used to restrict cochains. The
algebraic coefficient restriction has a finite-dimensional irreducible
factor of regular highest weight, with Lie intertwiners that separate
vectors. The analytic restriction has an irreducible admissible special
unitary constituent with intertwining projections. Essential unitarity
restricts to unitarity because the distinguished factor has multiplier
one.

The group-equivariant Wigner homotopy compares the distinguished
Casimir scalars using the original group-relative cohomology. The
assembly obtains a nonzero cocycle and restricts it to the Cartan complement
at the distinguished place and applies the two projecting intertwiners.
They detect a nonzero value of that restriction. The Casimir equality
annihilates the relative coboundaries by the special unitary Laplacian
calculation, so the resulting cocycle has nonzero class. The construction
uses the real product in Kottwitz (1992), p. 655, and the Casimir and
cohomology comparisons of Borel–Wallach (2000), I.5.3, and
Vogan–Zuckerman (1984), Proposition 5.4(c).
