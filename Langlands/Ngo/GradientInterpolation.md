# Interpolating gradients using traces

The lemmas here are elementary tools for bounding the order of a Jacobian
along a prime ideal. They use the product rule and alternation of the determinant.

Let a finite group act on a commutative ring \(R\), and let \(H\) consist of
the elements acting trivially modulo a prime ideal \(I\). Assume that the
cardinality of \(H\) is invertible. Suppose \(d\) satisfies the product rule,
vanishes at one, and \(L\) is a submodule containing all sums \(\sum_g d(gx)\).
Then `interpolate` supplies one \(b\notin I\) such that \(b\,d(x)\in L\)
for every \(H\)-fixed element \(x\).

To see this, maintain expressions
\[
T(x)=\sum_g ((gx)u_g+c_g d(gx))\in L
\]
whose coefficient sum over \(H\) is nonzero modulo \(I\). Initially all
\(u_g\) vanish and all \(c_g\) are one. To eliminate \(g\notin H\), choose
\(q\) with \(gq\ne q\) modulo \(I\) and put \(a=gq\). Replace \(T(x)\) by
\(T(qx)-aT(x)\) twice. By the product rule one step multiplies \(c_j\) by
\(jq-a\) and replaces \(u_j\) by \((jq-a)u_j+c_jd(jq)\). Two steps kill
both entries at \(g\), preserve all previously obtained zeros and multiply
the coefficient sum modulo \(I\) by \((q-a)^2\). After the elimination,
subtract \(x T(1)\) from \(T(x)\) for \(H\)-fixed \(x\). The remaining
coefficient of \(d(x)\) is the required sum.

If every row of a matrix lies in the span of the rows of a square matrix \(A\),
its determinant is a multiple of \(\det A\) by matrix multiplication. Suppose
instead the rows are in this span after subtracting multiples of one vector
\(r\), and \(ar\) lies in the span. Then multiplying the determinant by \(a\)
suffices. Expand one row at a time. The term containing \(r\) in that row allows
all remaining multiples of \(r\) to be removed by determinant-preserving row
operations. The scalar \(a\) can then be applied to the chosen row. The other
term has fewer rows to correct, giving the induction in `det_dvd_of_one_direction`.
