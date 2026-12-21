# Whittaker equivariance of the convergent Jacquet integral

AGIKMS v3 §1.8, p. 27, induces a Whittaker functional from the Levi by a Jacquet integral and its holomorphic continuation. This module constructs the functional in the region of absolute convergence on smooth sections and proves uniqueness for two supplied continuations. The hypotheses on the cell and its Haar measure are explicit.

Write $w$ for the long representative, $D$ for the domain of integration in $U$, and $V$ for the Whittaker subgroup of the zero Levi. `CellAction` gives a homomorphism $i(m)=wmw^{-1}$ into $U$, the matching $\chi(i(m))=\psi(m)$, a factorization $U=i(V)D$, and measure-preserving conjugations $n\mapsto i(m)^{-1} n i(m)$ of $D$. Assume also that multiplication in $D$ is measurable and its measure is right invariant.

For $u=i(m)y$ and $n\in D$, put $t=i(m)^{-1}ni(m)y$. Then $nu=i(m)t$, so
\[
 u^{-1}n^{-1}w=t^{-1}w m^{-1}.
\]
Covariance of the smooth section under the zero Levi gives the factor $\sigma(m)$, and the inducing functional turns this into $\psi(m)$. Now $\chi(n)\chi(u)=\psi(m)\chi(t)$. Thus the translated scalar kernel at $n$ is $\chi(u)$ times the original one at $t$. `CellAction.integral_translate` uses preservation of measure under the composite change of variables. `CellAction.functional` proves linearity by absolute convergence and packages the resulting functional in `Whittaker.functionals`.

Along $\nu+z\delta$, `CellAction.exists_on_region` applies `Flat.analytic_jacquet` on the open set where integrability on every section is assumed. The family is set to zero outside that set, with no assertion of analyticity there. `exists_continues` gives the `Continues` interface with identical initial and final domains when this set is connected and contains zero.

For a general parameter path, `Continues.unique` assumes two continuations on the same connected domain. Flat transport supplies a family through any section at any point of the domain. Its two evaluations agree on the nonempty open intersection of the initial regions by the integral formulas. The identity theorem gives agreement at the specified section. No multiplicity-one argument is used.
