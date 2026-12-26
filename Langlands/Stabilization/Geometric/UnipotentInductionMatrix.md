# Measured matrices for restriction and induction

This calculation combines the orbital normalization of J. Arthur,
*A stable trace formula I. General expansions*, §1, pp. 18–19, (1.4),
with the rational unipotent comparison in §2, pp. 30–34. It gives the
matrix entries used in the ordinary expansion at the original and
enlarged sets of places.

For a Levi induction $I$ and two series at the original set, write
$a_b$ for the ratio on the Levi and $c_x$ for the ratio on the group.
`LeviInduction.seriesMatrix` is the entry

$$a_b\,\operatorname{res}_\Gamma(x,b)/c_x,$$

where the arguments of restriction are the orbital indices of the two
representatives. `seriesMatrix_iff` applies `UnipotentInducedMeasureStatement`
with finiteness and ratios obtained by restricting the ambient series to
the target component. With semisimple support, `UnipotentBoundedStatement`
and a `RadicalMeasure` on each source row, a matrix evaluates constant
terms on all tests exactly when it equals this matrix.

Let $y$ be a Levi label for the enlarged set, $b$ its old label, $d_y$
its measure ratio, and $z_y$ the nonzero scalar assigned to the added
integral. `restrictedMatrix` has entry

$$d_y\,\operatorname{res}_\Gamma(x,b)/(z_y c_x).$$

The diagonal restriction row has only the entry $d_y/(z_y a_b)$ at $b$.
Multiplication by `seriesMatrix` therefore gives `restrictedMatrix`.
Multiplication by the weighted integral $z_y r(k_y)$ cancels the scale.
These are identities of entries, independent of the hypotheses on the
radical measures. Under the hypotheses of the constant-term calculation,
interchanging two finite sums gives `restrictedMatrix_apply`. Using the
unweighted unit row for any added test gives `restrictedMatrix_tensor`,
which evaluates the enlarged measured orbit on the tensor of the constant
term with that test. No division by its orbital integral is needed.
