# Edge coordinates of a relative positive chamber

For standard parabolics \(R\subset Q\), with simple-root sets \(I\subset J\),
`relativeChamberEdgeCoordinates` constructs the normalized edge of
\(\mathfrak a_R^Q\) for each \(\alpha\in J\setminus I\). The roots in \(I\)
vanish on the edge, the level projection to \(\mathfrak a_Q\) is zero, and
the other roots in \(J\) give the coordinates \(\delta_{\alpha,\beta}\).
The construction takes the dual vector to \(\alpha\) in the basis of simple
relative roots and subtracts its level projection to \(\mathfrak a_Q\).
The projection is annihilated by all roots of \(J\), so subtraction preserves
their evaluations. Uniqueness follows from the disjointness of \(\mathfrak a_Q\)
and the span of the coroots of \(J\).

The regular domain for the regularized pairing tests normalized pair exponents
on the edges of the relative positive chamber. This is the edge test of
Jacquet–Lapid–Rogawski, §12, used inside \(M_Q\) with the conjugated second
form. [H. Jacquet, E. Lapid and J. Rogawski, *Periods of automorphic forms*, p. 207](https://www.math.columbia.edu/~hj/S0894-0347-99-00279-9.pdf#page=35)

In the expansion of a \(\Gamma'\) term, an intermediate standard parabolic
\(R'\) projects the normalized pair exponent through \(\mathfrak a_{R'}^Q\).
If \(R'\) is proper in \(Q\), choose a simple root of \(Q\) outside \(R'\).
Its normalized edge lies in both \(\mathfrak a_R^Q\) and
\(\mathfrak a_{R'}^Q\), so the projected exponent evaluates there as the
original exponent. This gives `relativeGammaTermExponent_ne_zero_of_edge`.
For \(R'=Q\) the projection annihilates the relative component, giving
`relativeGammaTermExponent_same_level`.
