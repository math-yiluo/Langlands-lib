# Quadratic commutators on smooth germs

Let \(D_v\) denote constant directional differentiation on complex-valued
smooth germs of a real normed space. For finitely many real weights \(c_j\)
and directions \(v_j\), `quadraticOperator` is \(L=\sum_j c_jD_{v_j}^2\).
The contraction `quadraticGradient` sends a continuous real covector
\(\ell\) to \(w_\ell=\sum_j c_j\ell(v_j)v_j\).

The Leibniz rule gives \([D_v,M_\ell]=\ell(v)\operatorname{id}\), where
\(M_\ell\) multiplies by the complex-valued germ of \(\ell\). Expanding
\([D_v^2,M_\ell]\) then gives \([L,M_\ell]=2D_{w_\ell}\).
Constant directional derivatives commute, so
\([L,[L,M_\ell]]=0\). Applying the iterated commutator formula for lists
to \(d\) such multipliers gives
\[
(\operatorname{ad}L)^d(M_{\ell_1}\cdots M_{\ell_d})
  = 2^d d!\,D_{w_{\ell_1}}\cdots D_{w_{\ell_d}}.
\]

`eval_prod_directionalOperator` evaluates a product of constant
directional derivatives from a finite tuple on a smooth representative.
The proof peels off the last direction using the right currying formula
for the iterated Fréchet derivative. Evaluation in that direction is
continuous linear and commutes with the remaining derivatives.
