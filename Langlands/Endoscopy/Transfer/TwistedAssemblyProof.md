# Proof of the assembly of corrected twisted factors

The application of the factor laws uses the same geometric datum with its [torus correspondence](../TransferFactor/ToralRelativeStatements.md) as the raw comparison. The construction of the product pairing uses only the relative terms.

The theorem `twistedAssembly` proves `TwistedAssemblyStatement`. For any
`RelativeTerms` over a nonarchimedean local field of characteristic zero,
it constructs a relative bifactor for each corrected convention.
The proof of absolute realization and the matching criterion then assumes
`TwistedTransferFactor.RawStatement`,
`TwistedTransferFactor.FactorLawsStatement` and
`Transfer.TwistedNormalizationStatement`.

## Products and inverses of pairings

The product of two `TorusComplex` objects over the same group is formed
degree by degree. The actions, differential and regularity condition are taken
componentwise. Projection to either component sends cycles to cycles, and a
pair of cycles gives a cycle of the product. The product of two pairings
multiplies the two pairings evaluated on the projections. Its
multiplicativity in each variable follows by exchanging the two middle
factors of a product of four. A change by a boundary in the product changes
each projection by a boundary. Taking the pointwise inverse of a pairing
also preserves all four laws of `TorusComplex.Pairing`.

## The splitting value as a Tate pairing

Let `s` be a `SplittingTerm`. Its class `s.invariant` is represented by a
locally constant cocycle `z`. With the trivial second coordinate, `z` is a
cycle of `torusClasses`. On the dual side take the trivial first coordinate
and the fixed dual point `s.κ`. The comparison `weil_fixed_iff` of Galois and
Weil fixed points gives its cycle equation. On these two cycles
`tateClassPairing` reduces to `descendedTate` applied to `s.κ` and
`s.invariant`. By `descendedTate_eq_iff` this value is characterized by
`HasTorusValue`, which `s.value` satisfies by its definition. Hence the
pairing value equals `s.value`.

## The relative bifactor

For an ordered pair $(x,y)$ of indices let $i$ be the splitting value at
$x$ divided by the one at $y$, and let $c$ be `R.III x y`. Multiply
the Tate pairing of the splitting term at $x$,
the inverse of the Tate pairing at $y$, and the pairing of the third term.
On the joined cycles its value is $ic$. This gives one `PairingTerm` for
each ordered pair.

For the prime convention take the root products of `R.data` and these
pairing terms. Since `PairingTerm.deltaImp` is the inverse pairing value,
`Bifactor.relative` equals $r(ic)^{-1}$, where $r$ is the ratio of the root
products. This is `RelativeTerms.relative` for the prime convention.

For the renormalized convention replace each root product by
`conventionRoots`, which inverts every character, and replace each pairing
by its inverse. The value of each root term is the character applied to an
unchanged argument, so the product of the inverted values is the inverse
of `RootProduct.deltaII`. The relative factor becomes $r^{-1}ic$, which is
`RelativeTerms.relative` for the renormalized convention.

## Realization and matching

Apply the construction to `X.relativeTerms` and the given convention, and
fix the resulting bifactor $B$.

Let $\Delta$ satisfy `IsRaw`. By `RawStatement` it equals
`Transfer.coefficient` of a unique absolute factor $b$ with scalar one. The
orbit hypothesis `AlongOrbits` and the hypothesis `Normalized` give
`FactorLaw` for $b$ by `FactorLawsStatement`, with the prescribed characters
of the source and stable spaces. The first part of
`TwistedNormalizationStatement`, with scalar one, gives `Factors` $A$ with
relative datum $B$ and `rawFactor A` equal to that coefficient, hence to
$\Delta$. The predicate `Matches A` is by definition `MatchesWith` for
`rawFactor A`, so the two matching predicates agree for every pair of
tests.

Conversely, let $A$ be `Factors` with relative datum $B$. Then $B$ agrees
with the corrected relative product, and the second part of
`TwistedNormalizationStatement` shows that `rawFactor A` satisfies `IsRaw`.

These two directions give the description of the solutions of `IsRaw`.
`RawStatement` also states that transitivity of `R.data` is equivalent to
the existence of a solution of `IsRaw`. With the two directions this gives
the equivalence between transitivity and the existence of `Factors` with
relative datum $B$. No reference match is used, so the argument also covers
an empty matching locus.
