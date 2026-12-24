# The inverse coefficients on a smaller Levi interval

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.6.2, p. 566, remark (1), apply the approximation
statement recursively inside smaller Levis. On p. 567, equations (4)
and (5) then use the corresponding inverse coefficients on a common
regular set. `GermLeviStatement` justifies this passage for the explicit
finite root formula of `ProjectedCorrection`. It uses the logarithmic
functions of V.6.1, pp. 564–565.

Write \(a=\mathfrak a_M\), and let \(K\subseteq a\) be the split space
of a Levi containing \(M\). Its roots \(T\) are the roots of \(R\) that
vanish on \(K\). The statement identifies their central space with \(K\)
and the Levi spaces for \((T,a)\) with precisely those for \((R,a)\)
containing \(K\).

`IsProjectedTable` specifies the entries \(r_{LJ}\) used by the
triangular recursion for \(J\subseteq L\subseteq a\). Each entry is
`projectedRootSum`, with the Gram volume, both signs of the restricted
roots, and the factor \(q_L(\alpha)\log b_\alpha(H)/2\) of
`ProjectedCorrection`. The real multiples \(q_L\) and nonzero scales
\(t_L\) are common to the two systems on this interval. Tables of such
logarithmic functions exist for both systems. Values outside the
interval of comparable pairs do not enter the calculation. Identification
of the finite formula with a chamber limit is separate from this claim.

Let \(H\) be regular for \((R,a)\), and take any \(Y\in a\) such that
\(Y-H\in K\). This includes the representative obtained by subtracting
the projection of \(H\) onto \(K\). Then \(Y\) is regular for \((T,a)\).
For any two tables as above `LeviRowCompatibility` gives
\[
 \bar r_J^{T}(Y)=\bar r_J^{R}(H)\qquad(K\subseteq J\subseteq a)
\]
for the first inverse row of (4). In particular the two lifts of the
signed coefficient at \(K\), evaluated on the same induced distribution
\(d\), agree pointwise. The sign in (5) is \((-1)^{\dim a-\dim K}\).
This last identity holds for a coefficient in any complex vector space,
so it preserves the measure coordinates of \(d\).
