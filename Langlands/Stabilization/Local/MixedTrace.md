# Mixed local insertions and absolute convergence

`MixedTrace.Statement` is the passage from the local estimates to (4)
and the summation using (3) in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, X.7.3, pp. 1231–1233. The normalization
of the finite tensors is that of `FiniteTraceBound`.

Let \(V\) be the finite places under consideration. A member of the
index family \(I\) specifies local unitary representations at these places.
At the common imaginary parameter \(p\) in a finite-dimensional real
inner product space \(A\), let \(C_i(p)\) be `constantValue` and
\(D_i(p)\) be `epsilonValue` at the given local torus parameters \(s(p)\).
Thus \(D_i\) sums the products with one finite-place epsilon insertion.
All height monomials of \(s\) must vary continuously in \(p\).

Write \(a_{vi}\) and \(b_{vi}\) for the archimedean constant and epsilon
characters. The function `row` is
\[
 t_i(p)=D_i(p)\prod_{v\mid\infty}a_{vi}(p)
       +C_i(p)\sum_{v\mid\infty}b_{vi}(p)
                       \prod_{w\mid\infty,\ w\ne v}a_{wi}(p).
\]
The finite-place hypotheses are `FiniteTraceBound.Conditions` and the
three named local statements for the bounds. The archimedean inputs
are continuous and satisfy `Rapid`, the estimates (5) and (7) in the
common twist variable with local size \(|m_v(i)|\).

Set \(r_i=\sum_{v\mid\infty}|m_v(i)|\). Then the \(t_i\) are continuous,
and for every \(N\) one constant bounds
\((1+r_i+\|p\|)^N|t_i(p)|\) over all \(i,p\).
Given coefficients \(z_i\) with
\(\sum_i|z_i|/(1+r_i)^k<\infty\) for some natural \(k\), the functions
\(g_i=z_i t_i\) are integrable, the series is absolutely convergent at
every parameter, and
\[
  \sum_i \int_A |g_i(p)|\,dp < \infty .
\]
In fact for each \(N\) there is a summable family of uniform bounds for
\((1+\|p\|)^N |g_i(p)|\), and its integrals are also summable.

This is a result for the factored spectral expression. Applying it to
the twisted discrete expansion requires its local factorization and the
weighted counting estimate (3), including the proper Levi terms.
