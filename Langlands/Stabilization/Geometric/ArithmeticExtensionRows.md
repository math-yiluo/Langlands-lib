# Arithmetic extension rows at one finite place

This construction combines the single-place form of Arthur, *A stable
trace formula I*, (8.1)–(8.2), pp. 104–106, with the extension orbits
of *On the transfer of distributions. Weighted orbital integrals*,
(9.14), pp. 91–94. The latter enter the regrouping in *A stable trace
formula I*, Lemma 10.2, pp. 133–134.

## The placement

`ArithmeticRow` fixes settings $G,M$ for the ambient group and the
Levi. Equality of the triples consisting of the Levi, central torus and
character identifies the central data with those of the coefficient
case. A realization and transfer setup for a global datum on $M$ supply
the parameters of `AddedModel` at $S=V\cup\{q\}$ with $q\notin V$.
The regular weighted identity `FundamentalAt` is an input in the
unramified case.

To place the dual Levi, pull the ambient Galois L-group back to the
Weil group of $M$. `Inclusion` is an injective homomorphism over that
Weil group. For `placement` the hypothesis `Standard` says that the
conjugation cocycle of the global datum is a **global** coboundary.
This is stronger than the local conditions in `Setting.Datum`.
`standardDatum` keeps the subgroup, element and conjugation cocycle
and supplies the cohomology proof for the trivial class. Ellipticity
comes from `AddedModel`. This standard placement construction is
restricted to data satisfying the extra global hypothesis.

## Comparison at the product and flag positions

For given orbit positions and blocks, `ProductIntegrals` uses the Levi
at the base product position. The endoscopic class is common to the
positions for a given transported label. A bijection of ordinary classes,
measured transfer on spanning finite Hecke tests and comparison of the
weighted orbital integrals are required at each product position.
`StableFlags` requires matching of the stable recursion under the finite
action and `FlagRow` at each marked point. These two structures make
no global coboundary assumption.

`ProductRow` adds the standard placement, a complete extension list,
representatives, comparison of the fixed centres at the base positions,
and the normalization by `iLevi`. `GlobalOrders` records the ambient
and Levi order computations of `OrbitPositions.ofWeights`.
`onePlace` constructs the singleton local model, applies
`StableLevel.factor_at` to obtain every transfer factor, and derives
the two centre indices by `extensionIndices`. This uses the raw families,
membership of the case and its proper Levis, and the conjugacy measure
statement. `stableRows` composes the finite action with the projection
from the Levi stabilizer and uses `OnePlace.ofOrdinaryRows` at the marked
points. The resulting `StableRows.classes` computes the coefficients
and stable values at all extensions.
