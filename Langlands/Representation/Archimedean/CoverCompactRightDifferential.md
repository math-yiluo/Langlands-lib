# The right differential on the covered maximal compact subgroup

Let \(\widetilde K\) be the preimage of a maximal compact subgroup in a
finite central cover of a real reductive group. Let \(u\) be a continuous
function on \(\widetilde K\) with values in a real normed space. Suppose
its right derivatives along the members of a compact Lie algebra basis
exist at every point and are continuous. The map
`coverCompactRightDifferential` pairs the basis coordinate forms with
these derivative values. It depends continuously on the base point in
operator norm.

The basis formula for `hasDerivAt_coverCompactRightTranslate_basis`
identifies the derivative on each exponential line. The one-parameter
group law gives the same formula at every point of the line, with the
base point translated along the line. In `hasFDerivAt_coverCompactExp`,
the mean-value estimate on \([0,1]\) bounds the difference between the
increment of \(u(k\exp(tY))\) and its proposed linear term. Continuity
of the differential makes this bound \(o(\lVert Y\rVert)\), since the
whole segment \(tY\) stays in the ball of radius \(\lVert Y\rVert\).
Thus the proposed map is the Fréchet derivative at zero in the
translated lifted exponential.
