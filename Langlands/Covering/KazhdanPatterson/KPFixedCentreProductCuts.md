# Operators for full products of local central averages

`KPTraceCoverData.HasProductCuts` relates two restricted test families with
the prescribed central characters to two global tests and their operators.
The full central averages are the specified products. The ordinary test uses
the norm-one central character, and the other character pulls back to the
chosen character of the full covered centre. The cut operators are trace
class, with cuspidal image required on the ordinary side.

## Construction from compact tensors

`HasRestrictedPair.products` converts the two finite-product identities in
`kpTraceFactoredPair` into product identities uniform on sufficiently large
finite stages. Use `HasKPTestProduct.of_finprod` with eventual normalization
on the levels. On the ordinary side first assemble an adelic matrix from a
restricted tuple, evaluate its coordinates, and then restrict to determinant
norm one.

`RealizesTensor.exists_productCuts` assumes a tensor realization with the
given central measures, compact tensor factors satisfying
`kpTraceLinearRegularity` and `CoverRegularity`, and a restricted pair of
local central averages. In particular these regularity assumptions include
a supercuspidal factor on each side. Choose the two central cutoffs and
use rational triviality to form both tests. The character identity for the
covered quotient follows from the splitting formula for the second
coordinate. Apply the product calculation to the full averages. The
ordinary operator comes from `kpTraceLinearRegularity.word` with the empty
exceptional set. `RealizesTensor.exists_coverOperator` gives a trace on the
rational quotient. Transport it by the unitary intertwiner using
`kpTraceOperatorTrace.realizesCut` to obtain the covered cut operator on the
specified automorphic space. The two central measures are retained.

## Comparison on a given sector

The matching hypothesis allows either kind of matching at infinity in `HasEllipticMatchingFactors`.

`HasProductCuts.cofiniteTrace` assumes rank at least two, spherical orbital
transfer, compatible Haar measures by pushforward and matching of the
factors with regular elliptic support at one common distinguished place.
For the indicated cuspidal source, including split triviality, sphericality
at infinity, irreducible metic witnesses and compatible central characters,
the trace of the ordinary compression equals the sum of the covered weights
on all almost-everywhere lifts in the given central sector expansion.

This follows from `HasEllipticMatchingFactors.cofiniteTrace`. The unit
condition comes from `HasRestrictedPair.outsideUnits` and triviality on the
positive split factor. `eventually_tameTargetsOutside` supplies the tame
targets used in isolation. The comparison itself uses only the properties of
the product cuts, independently of the method for constructing them.
