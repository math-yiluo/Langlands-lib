# Growth separation for block diagonal matrices

`Langlands.GeneralLinear.BlockShape.powerChamber` proves
`Langlands.GeneralLinear.BlockShape.PowerChamberStatement`. The argument is
elementary over a field with a Hausdorff topology for which addition and
multiplication are continuous. It uses no continuity of inversion.

Suppose the rows in block \(i\) of \(b^k x^k\) tend to zero. Right
multiplication by any fixed matrix preserves this limit by finite summation.
Left multiplication by a Levi element uses only rows of the same block.
Applying these facts to both the forward and inverse tests proves stability
of the chamber under Levi conjugation.

For \(i<j\) and two chamber elements \(x,y\), the \(ij\) block of
\(x^k g y^{-k}\) tends to zero. Indeed, the last factor is block diagonal,
so only its \(j\)-th block occurs. Insert the scale \(b^k\) on the first
factor and \(b^{-k}\) on the last, and take limits in each product. If
\(xg=gy\), the expression is constant with value \(g\). Uniqueness of limits
gives a zero block. The same argument with the inverse elements and the
reciprocal scale treats the other ordering, proving that \(g\) is in the
Levi.

For an element of the upper unipotent radical take \(y=x\). Normalization
by the Levi keeps the diagonal blocks equal to the identity and the lower
blocks zero. The upper blocks tend to zero by the preceding limit.
Apply this also to the inverse unipotent element to obtain convergence in
the topology of the units.

Finally let \(xg=gD\) with \(D\) diagonal. In row \(p\) and column \(q\)
the test on \(b^k x^k g\) gives convergence of
\(g_{pq}(b d_q)^k\) to zero. If \(g_{pq}\ne 0\), multiply by its fixed
inverse, and apply the same argument to the inverse matrices \(x^{-1}\)
and \(D^{-1}\). These are precisely the scalar band tests for \(d_q\) in
the block of \(p\). For \(g=1\) this proves necessity on the diagonal.
Sufficiency follows by taking powers of the two diagonal matrices directly.
In general the determinant expansion of \(g\) has a nonzero term. Inverting
the indexing permutation of that term selects a nonzero entry in each row
with pairwise distinct columns, giving the required band assignment.
