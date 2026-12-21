# The generalized Weyl discriminant and admissibility

The conventions here come from J. Arthur, *A stable trace formula I. General
expansions*, §1, pp. 15–17. The predicates concern the coefficient space.
In applications to a group one takes the image under the coefficient map.
For distributions Arthur takes this image on the semisimple part of the
support. The hypotheses on \(V_{\rm ram}(G,\zeta)\) and
\(Z(\mathbb A)=Z(F)Z_S Z(\mathfrak o^S)\) on p. 15 belong to the group
application and are separate from this arithmetic test.

## The polynomial

For a connected reductive group scheme \(G\) over a field \(k\) and
\(g\in G(k)\), `weylPolynomial` is
\[
  \det(XI-(\operatorname{Ad}(g)-I))=\det((1+X)I-\operatorname{Ad}(g)).
\]
The representation acts on the additive group of the kernel of reduction
from dual numbers, with the Lie algebra vector space structure. Affineness
and smoothness give finite dimensionality. The characteristic polynomial is
monic, so its lowest nonzero coefficient `weylDiscriminant` is nonzero,
also when its constant term vanishes. For conjugation by \(x\) the proof
uses the linear equivalence given by the unit \(\operatorname{Ad}(x)\).
It conjugates the shifted operators, hence preserves their characteristic
polynomials and the discriminants.

## The arithmetic test

Let \(F\) be a number field and let \(S\) be finite. `PolynomialTuple F S`
is the product of \(F_v[X]\) over \(v\in S\). `Admissible F S C` requires
that \(S\) contain all archimedean places, that \(0\notin C\), and that
every \(p\in F[X]\) whose localizations belong to \(C\) and whose coefficients
are integral outside \(S\) have lowest nonzero coefficient a unit outside
\(S\). The multiplicative valuations use the bounds \(\le 1\) for integers
and \(=1\) for units. The quantifier includes coefficient vectors with no
rational lift to the group.

Arthur's vectors of length \(d+1\) are encoded by polynomials supported
in degrees \(0,\ldots,d\). For sets in this range the test is unchanged by
allowing arbitrary global polynomials. At any one archimedean place the
coefficient map is injective, so vanishing of every higher coefficient there
implies vanishing over \(F\). In `AdelicAdmissible` the projections to \(S\)
must lie in some admissible set and every coefficient away from \(S\) must
belong to the corresponding ring of integers. For tuples of degree at most
\(d\) the witness set can always be intersected with the same degree bound,
since passing to a subset preserves the test.

For a singleton obtained by localizing \(p\), the lemma
`admissible_singleton_iff` uses `localizePolynomial_injective` to reduce
the universal test to the implication for \(p\) itself. In the adelic
case `diagonalPolynomial_integral_iff` identifies integrality in the
completion with the valuation bound on the rational coefficient. Thus
`adelicAdmissible_diagonal_iff` requires both integrality and the unit
condition, in addition to \(p\ne0\) and inclusion of the infinite places.
The converse uses the singleton at \(S\) as witness.
