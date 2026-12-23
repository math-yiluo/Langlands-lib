# Restriction of normalized matching rows to weight-zero roots

`AdaptedNormStatement` supplies the factor condition of `Row.Adapted`
for the Levi rows defined by restriction in `GLComparison.ofRows`.
It is an internal consequence of the matching datum and the root
calculation for central translates in `LocalPrincipalFactorLine`, used
in the principal Jacquet comparison in Xu, Appendix A.

For a product displayed at a scalar by `RootLine`, the subproduct
`RootLine.zeroProduct` consists of the original terms on the orbits with
weight zero. The first assertion gives `Bifactor.RootRestriction` from
this subproduct to the ambient one and equality of the two products.
A root with nonzero weight is asymmetric, so the omitted terms have
trivial character. For the weights of a cocharacter defining a Levi,
the zero weights select the roots centralizing the cocharacter.

The second assertion concerns an ambient row with the factor formula
of `NormRowsStatement`. Suppose every rational match on its source list
has such a display. The scalar and the root data may vary with the match.
If both lists have distinct points and each representative is adapted
to its parabolic chart, the row is adapted. This uses the ambient
pairing on the restricted list of matches, along with the weight-zero
root products. It concerns the matching equations obtained by
restriction. It makes no identification with a separately normalized
system of absolute factors on a Levi group.
