# Support ranks in maximal classical Levi coordinates

`ClassicalLevi.RationalData.packet_rank_drop` compares the connected
packet support ranks of \(\pi\) and \(\sigma\) when the Levi of a maximal
parabolic has coordinates \(\mathrm{GL}_k(E)\times H\). It applies if
\(\pi\) occurs in normalized induction from \(X\boxtimes\sigma\), or if
that tensor occurs irreducibly in the normalized Jacquet module of
\(\pi\) in the sense of `ClassicalLevi.Occurs`. The residual
representative is transported to \(H\) by the given isomorphism of
topological groups.

Suppose \(X\) is a subquotient of normalized induction of an admissible
irreducible \(\tau\) from a parabolic of the general linear factor.
Fix a standard cuspidal series for \(\sigma\). `Refinement` identifies
the three subgroups of the resulting inner parabolic in the maximal Levi
with the corresponding products. It also requires that each maximal
radical of the refined Levi contain a factor radical as in
`LeviProduct.CoversAt`. On the left the specified radicals must have
zero coinvariants on \(\tau\). If restriction from the refined supporting
Levi to the residual supporting Levi has `LeviRestriction` data with
kernel dimension \(n\), the equality is
\[
  \operatorname{rank}(\pi)=n+\operatorname{rank}(\sigma).
\]

The proof composes the conjugated standard Levi coordinates with the
inverse of the residual chart. In `productTensorIso` the identity on
the tensor product intertwines the two actions because the residual
chart and its inverse cancel. `product_induction` uses the normalized
induction isomorphism in these coordinates. `product_jacquet` uses
`occurs_standard_iff`, translates the invariant-subspace presentation
to a smooth subquotient, and moves the equivalence to the ambient
Jacquet module. Irreducibility of the tensor forces its left factor
to be nonzero. The radical inclusions give product cuspidality by
`LeviProduct.cuspidal_right`, so both cases follow from
`RationalChart.product_rank_drop`.

This internal calculation concerns the support rank in the sign
comparison of AGIKMS, §§4.4 and 5.4 and Appendix B. It assumes connected
packet charts and the stated subgroup and character data.
