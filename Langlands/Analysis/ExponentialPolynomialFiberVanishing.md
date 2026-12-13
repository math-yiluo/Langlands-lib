# Leading fibers of a decaying exponential polynomial series

Suppose \(p_i\in\mathbb C[X]\) have degrees bounded by \(d\), and the
unordered sum \(\sum_i p_i(t)e^{z_i t}\) equals \(f(t)\) for all sufficiently
large real \(t\), where \(f(t)\to0\). Let \(B\) be a finite set of imaginary
frequencies. Suppose every term with nonzero polynomial and \(z_i\notin B\)
has \(\Re z_i\le-\delta\) for a fixed \(\delta>0\).
`hasSum_zero_of_neutral_exponentialFiber` proves that for each \(b\in B\)
and \(x\in\mathbb C\),
\[
 \sum_{i:z_i=b}p_i(x)=0.
\]
In particular there can be infinitely many indices at the same frequency.

The proof derives the result from `exponentialPolynomialLeadingVanishing`.
Choose \(T\) in the range of convergence. On each frequency fiber, the
sums of polynomial values at \(T,T+1,\ldots,T+d\) exist by division by the
common nonzero exponential. `exponentialFiberPolynomial` interpolates those
sums by the Lagrange formula. Applying the same formula to each original
polynomial proves that the interpolant at any complex argument equals the
sum of the fiber at that argument. Regrouping the convergent series by
frequency therefore gives a series with distinct exponents and the same
gap. Its neutral polynomials vanish by the cited theorem.
