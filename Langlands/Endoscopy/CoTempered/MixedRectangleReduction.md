# Reducing the mixed trace identity to cuspidal induction

`MixedRectangleReductionStatement` says that the following two hypotheses
imply `MixedIrreducibleTraceStatement`.

* `TwistedAubert.CuspidalReversalStatement` compares the signed terminal
  quotient of a paired cuspidal induction of length \(2a\) with the
  induction in reverse order. Its two inducing actions fix all the
  respective Whittaker functionals. The sign in degree \(m=2a-1\) is
  \((-1)^m(-1)^a\).
* `MixedOperators.RectangleQuotientsStatement` supplies a cuspidal list
  and its reverse for the two transposed rectangular Langlands labels.
  It gives quotients spanning the spaces of maps onto the two ordered
  models and onto the final irreducible head from the reversed induction.
  The list has reflected real exponents.

The conclusion is the alternating twisted trace formula for the single
mixed block \(\varphi_0\boxtimes S_2\), with the normalizations and all
the quantifiers of `MixedIrreducibleTraceStatement`. Its source is AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Proposition 4.5.1, printed p. 94.

The implication is a derived reduction on general linear groups. The
ordinary Aubert swap identifies the target up to sign. The spanning
properties allow the actions on the two inductions to determine the
actions on the irreducible quotients via Arthur's Whittaker normalization
(AGIKMS §1.4, p. 18). The Euler sign cancels the factor \((-1)^m\)
and the reflected pairs account for the remaining \((-1)^a\) in
`MixedCross.sign` (compare AGIKMS §4.3, p. 84). Both comparisons are
hypotheses of the reduction.
