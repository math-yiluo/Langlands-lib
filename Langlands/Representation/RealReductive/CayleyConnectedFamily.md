# A full family of inverse Cayley transforms in a connected group

Let the ambient real reductive group be topologically connected. Let
$F$ be a `CorootFamily` of length $m=n+1$ on a theta-stable Cartan.
Thus the $m$ strongly orthogonal real roots come with real root triples,
the split part has dimension $m$, and $F$ contains a compact vector $X$
whose vanishing roots are covered up to sign by the family. Assume the
split part of the inducing pair $P$ equals that of the Cartan.

`CorootFamily.hasLimitSumAt` takes an irreducible discrete series $\sigma$
of the zero Levi of $P$ with two additional properties.

* Each coroot sign belongs to that zero Levi and has a nonzero eigenvector
  in $\sigma$ with the prescribed parity scalar (`HasParity`).
* The restriction of $\sigma$ to the identity component contains a
  discrete series with trace-dual parameter vector $X$ (`HasSeriesVector`).

`CorootFamily.SupportsSeries` groups the split part equality with the
parity and series vector conditions. It is defined for families of any
length, independently of connectedness and irreducibility.

Under the assumptions above, normalized induction at **zero exponent** is unitary and has an
orthogonal Hilbert sum of $2^m$ irreducible unitary limits of discrete
series. The limits have a common compact Cartan and a common parameter
regular on compact roots, with trace-dual vector $X$. This count includes
multiplicities. `CorootFamily.hasFineInductionSum` applies the fine limit
criterion of `CayleyCommonParameter` to the sum.

## Proof

First assume the coefficient is unitary and the family satisfies
`InChamberOrder`. This means that the first nonzero value of a positive
restricted root on the ordered coroots is positive whenever there is such
a value. `sumThrough_of_order` follows `CayleyFamilyDescent` with the
induction hypothesis `HasLimitSumThrough` of `CayleyConnectedStep`.
The coverage of vanishing roots gives abelianness of the centralizer
of $X$ in the compact Lie algebra.

For a single coroot, the inverse Cartan is compact by the dimension
formula. As in `CayleySeriesVector`, use the compact centralizer to place
the connected discrete series parameter on the chart's zero Levi Cartan.
The parity eigenvector starts the two-term sum by `terminal_sumThrough`.

For a longer family, choose a rank-one chart from the first triple.
`exists_componentConstituent_hasSeriesVector` selects an irreducible
unitary discrete series constituent retaining $X$. Apply induction to
the tail inside the identity component of the new zero Levi. Chamber
order and parity descend by `tail_inChamberOrder` and `tail_hasParity`.
The first coroot lies in the closed chamber, its sign has the required
eigenvector, and the chart's zero Levi Cartan contains $X$. Thus
`extend_sumThrough` doubles the sum and retains the vector. No
connectedness hypothesis on the whole zero Levi enters this recursion.

Finally the split-part equality gives cuspidality and the discrete series
hypothesis supplies unitarity. Choose a chamber ordering the family by
`exists_orderedRegular`. The theorem
`exists_isometryEquiv_withRegular_of_connected` gives an equivariant
isometry onto the induction in the original chamber for basic data and
imaginary exponent. It follows by replaying the proof of
`CayleyChamberEquivalence` under `InnerOrbital.DenseInner`, with the
Levi density substitution of `CayleyConnectedWall`. Topological
connectedness gives inner type and density in the represented image.
Transport the orthogonal sum along this isometry, leaving its individual
limits and their parameter unchanged.
