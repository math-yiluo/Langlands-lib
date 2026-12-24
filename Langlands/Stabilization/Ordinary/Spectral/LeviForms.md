# Proper Levi forms at one radius

Arthur, *A stable trace formula III*, §4, pp. 53–59, decomposes the
expressions in (4.5) and (4.6) into integrals against Schwartz functions
of imaginary shifts in Lemma 4.3. This module connects such expressions
to `LeviExpansion` in `LeviTruncation`.

`leviForms ρ r` is the complex submodule of functions of a multiplier
which, on bounded tests, equal finite sums of `LeviTerm.value` for the
given action and real strip. No conditions are imposed off these tests.
The empty sum represents zero. Disjoint union gives addition, and
scaling the height coefficients gives scalar multiplication.
`leviForms.congr` therefore only needs equality on bounded tests.

For a `LeviFamily` with nontrivial shift space in `Type`, the integral
of a Schwartz density against the restricted multiplier belongs to
`leviForms`. Use a single height function, the Fourier transform of the
density. The inverse transform recovers the density, so
`integral_heightDensity` and `LeviFamily.atZero_eq` give the required
identity. Conversely, any height expression with a Schwartz density
representing its pairing on Schwartz functions gives a member by this
criterion. `leviForms.lattice` uses `exists_heightDensity_of_lattice`
to supply the pairing for a finite sum of Schwartz functions translated
by lattice points with rapidly decreasing coefficients. Rapid decrease
remains a hypothesis here.

`LeviExpansion.combine` applies submodule closure at each nonnegative
radius. Each summand can use its own map of nonnegative radii and
radius-dependent coefficient. This allows a finite auxiliary sum once
its individual expressions have been written on the same multiplier space.
