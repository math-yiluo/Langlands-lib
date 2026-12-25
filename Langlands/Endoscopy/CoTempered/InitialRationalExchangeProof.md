# The two named constituents of a maximal cuspidal induction

`initialRationalExchange` proves
[`InitialRationalExchangeStatement`](InitialRationalExchange.md). It uses
Aubert, Corollaire 1.10(b), p. 2183, through
[`rationalCorollary110b`](../../Representation/Aubert/General/RationalCorollary110bProof.md)
and the canonical rational comparison.

Pull the two labels back along the chart. Each is irreducible and therefore
has composition length one. Applying the integral length map to the given
class equality shows that the induction has length two, hence is not
irreducible. The cuspidality hypothesis is converted by
`isCorollaryLeviCuspidal_iff_isLeviCuspidal` into the form the corollary
uses, so the corollary applies to $\sigma$ and the parabolic of $J$ in the
chart's standard family. A second use of the equality takes the coefficient of the first
label in the composition factors. This coefficient is positive since the
other term is nonnegative. Thus the first label occurs as a subquotient.
Reversing the terms gives the same conclusion for the second label.

The corollary gives some irreducibles $R,S$ in a short exact sequence and
exchanges their classes by the signed alternating operator. The coefficient
just computed would vanish in $[R]+[S]$ if neither class matched the first
label. Hence the first label is equivalent to one of them. Cancelling its
class identifies the second, and `named_exchange` transfers the two
operator equalities in either order.

For each label the original cuspidal representation and the subquotient
witness give membership in the series of $J$. Moving the factor
$(-1)^{|J|}$ across the equality is valid since its square is one. Now
`LocalGroup.RationalChart.atGroup_dual_iff` identifies the other label as
the connected dual.
