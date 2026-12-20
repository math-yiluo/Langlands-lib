# Local Picard actions and extension of coefficients

The change of coefficients in Ngô §3.5.1 involves both the affine
Springer fibre and its symmetry group. `DiscScalars.actionIso` gives
the compatibility with twisting for a `SectionSymmetry` whose section
orbit lies in the chosen open. Given a coefficient map $k\to K$ and
a compatible pair of parameter discs, the group isomorphism is
`picardIso` for the section stabilizer. The space isomorphism is
`springerIso` for the two reference sections. The action over $k$ is
evaluated on the underlying $k$-algebras of the $K$-tests.

The crucial square compares the two specialized homomorphisms from the
section stabilizer into the ambient group on a common test disc.
`SpringerDatum.comparison_hom` identifies each with the pullback of the
canonical stabilizer inclusion followed by the pullback comparison.
Projecting into the original group thus gives the same map on both sides.
`comparison_square` proves the equality by the two pullback universal
properties.

For a class in a stable subset choose an integral action on a framed
representative, then a twist by a framed representative of the acting
class. The square allows `changeTwist` to transport this twist with the
same underlying quotient and frame. `equiv_act` evaluates both actions
using these choices and `Picard.act_val`. Applying this to the two stable
Springer loci gives equivariance on every test algebra.
