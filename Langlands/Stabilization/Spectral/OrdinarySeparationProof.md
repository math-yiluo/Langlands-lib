# Proof of simultaneous ordinary separation

`ProperFamily.coefficient_independent` first compares the families
assembled using labels $s$ and $j$. The standard-at-zero input gives
uniqueness of each return map on the fixed source and target. Thus the
families have the same intertwining maps. Once the selection is changed
to $j$ in the first family, all other data agree by construction. The
integrands at $j$ agree by `trace_piDisc`, hence the coefficients agree.
The lemma is stated for an arbitrary datum `B`, so it also covers
twisted data.

`ordinarySeparation` applies `EllipticSeparationStatement` with the
ordinary datum and its norm-one slice. The initial label $s$ supplies
integrability and the absolute sum at `infinitesimalRadius`. The
hypothesis `HasEllipticSelection` at $s$ also serves at every other label
$j$ of the image: it involves only the actions of the ambient family and
the selections at the labels, and these do not depend on the label used
to assemble the family. Separation is thus applied again at each $j$.

The split character is trivial, so the canonical label is $j$ and the
character shift fixes the test. `ordinaryDatum.splitTest_zero` identifies
the test on the fibre with the original test. `ProperFibreStatement` is
applied with the transfer and standard operators of the family assembled
at $j$. It gives trace class of each proper compression and, with
`LeviWeylCountStatement`, identifies the integrated remainder with
`ProperFamily.orbitSum`, the sum using orbit multiplicities and the
semistandard weight. Substituting the test and this sum in the separation
at $j$, then applying coefficient independence, gives the assertion with
the same ambient family as in the radius sum.
