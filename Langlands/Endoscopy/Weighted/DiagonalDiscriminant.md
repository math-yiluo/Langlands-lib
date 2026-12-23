# The ambient discriminant in Levi generator coordinates

Let $D$ be a based root datum, $S$ the chosen subsystem, and $C$ a
`LeviQuotientChart` identifying the full character lattice with that of $P$.
For a field $k$ and a homogeneous polynomial presentation $T$ of the Weyl
invariants of $P$, `C.ambientDiscriminant T` is the polynomial in the basic
invariants corresponding to
\[
  \prod_{i\in D.I} d\alpha_i.
\]
The product runs over all ambient roots, including both signs. This gives the
regularity condition on the Levi base required for interpolation on the marked
fibres in `DiagonalOpenSections`.

## Restriction and symmetry

`restrictInvariant` transports an ambient invariant along the lattice
isomorphism. Each Levi Weyl element acts on the ambient lattice through an
ambient Weyl element, by `leviWeyl_le` and `leviWeyl_univ`. Hence it fixes
the invariant. For matching actions the two transports of a character agree
up to a Levi Weyl element. The equality on linear forms determines an equality
of algebra maps on the toral algebra. Applying it to an ambient invariant
removes the correcting Weyl element and gives equivariance of restriction.
Since a root datum automorphism permutes the roots, the discriminant itself
is fixed. Thus `inOpen_ambientDiscriminant_iff` reduces nonvanishing on all
deck translates to one evaluation.

## Degree and evaluation

In ordinary toral coordinates the product is homogeneous of degree $|D.I|$,
as each character differential is homogeneous of degree one. By
`InvariantCoordinates.weighted_iff` the polynomial in the basic invariants
is weighted homogeneous of that same degree. Every generator has positive
integer weight, so the sum of the exponents in any monomial in its support
is at most $|D.I|$. This argument also allows a zero polynomial.

For a toral vector $x$ over a field extension, evaluating at the generator
values recovers the original invariant point by `point_values`. The lift of
that point evaluates the transported form of each root at $x(\alpha_i)$.
The product is therefore nonzero whenever $x$ is regular. No additional
restriction on the characteristic enters these computations.
