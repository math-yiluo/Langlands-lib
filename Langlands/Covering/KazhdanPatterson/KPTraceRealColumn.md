# A weighted comparison for real columns

This is a real analogue of the column change of variables in
`KPArchColumnIntegral`, specialized to squaring the spectral parameters.
Passing from complex to real entries changes the density of the squared
coordinates. The extra factor `realColumnWeight` measures this change
relative to the square root of the complex Jacobian.

Let \(x\) be a list of \(k\) distinct positive numbers and \(P>0\).
For \(y\) in `columnDomain x P` put \(u=\texttt{withProduct}(P,y)\).
Write \(p(z)=\prod_{i<j}(z_i+z_j)\) and
\[
 W=2^k p(u)/p(x),\qquad
 s=\sqrt{\frac{\prod_{i,j}(x_i+u_j)}
                  {2^k(\prod_i x_i)p(x)p(u)}}.
\]
These are `columnWeight 2 x u` and `realColumnWeight x u`.
Let \(X=\texttt{columnSquares}(x,P,y)\) and
\(Y=\texttt{columnSquares}(x^2,P^2,y^2)\), using componentwise squares.
For measurable complex functions on \(\mathbb R^k\),
`integral_real_column_sq` gives
\[
 \int_{\mathbb R^k} F(v)\,dv=\int_{\mathbb R^k} G(w)\,dw
\]
provided \(s F(v)=\sqrt{W} G(w)\) for all such \(y\) and all real
columns satisfying \(v^2=X,\ w^2=Y\). The integrals use the Bochner
integral convention in Lean.

Factoring differences of squares in the nodal formula gives
\[
 Y_i = X_i\frac{\prod_j(x_i+u_j)}
                  {x_i\prod_{l\ne i}(x_i+x_l)}.
\]
Taking products gives \(\prod Y_i=s^2 W\prod X_i\).
Both column parametrizations are bijections onto the positive orthant,
so the hypothesis makes each integrand independent of coordinate signs
off the coordinate hyperplanes. Taking absolute values contributes
\(2^k\), which cancels the constant factor in the Jacobian of squaring.
Thus the integral of \(F\) becomes the positive orthant integral of
\(F(\sqrt X)/\sqrt{\prod X_i}\), and likewise for \(G\).
The product identity converts the assumed comparison to one with
factor \(W\) for these densities. `integral_columnSquares_pow` then
gives the result.
