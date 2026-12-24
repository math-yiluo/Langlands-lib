# A degree bound for interpolation on a marked fibre

Let $d=[K:k]$ and suppose $n>0$. A split marked fibre of the diagonal pencil has parameter zero. For every root coordinate and every point $o$ of this fibre, $o(z_\sigma)^n=a_\sigma\ne 0$. The primitive root in the pencil data ensures that $n$ is invertible in $K$.

`FibrePoint.projector` is the geometric sum

$$
\frac{1}{n}\sum_{j=0}^{n-1}\left(\frac{z_\sigma}{o(z_\sigma)}\right)^j.
$$

At $o$ this evaluates to one. At any point whose $\sigma$ coordinate differs, the ratio is a nontrivial $n$th root of unity. Multiplication by the ratio minus one shows that the sum vanishes there. The expression lifts to degree $n-1$ on the two charts by padding its term of exponent $j$ by $n-1-j$ powers of the coordinate that equals one on the first chart.

The product over the $d$ automorphisms gives the indicator of $o$ since the root coordinates and the parameter determine a point. `bounded_interpolate` combines these indicators with the prescribed values to interpolate at every split point in degree $d(n-1)$.

For values compatible with Frobenius, `Rational.bounded_interpolate` uses the trace argument of `DiagonalJetDescent` on the pair of functions. Each conjugate of the interpolating function still has the prescribed values by Galois compatibility. Multiplying the pair by a scalar of trace one before taking its trace therefore preserves these values. By `Piece.trace` both functions descend in the same degree. This gives a bound independent of the cardinality of the ground field at fixed $d,n$.
