# Computing the trace from one local coefficient

`localAction` first applies `isometricActionIntegrand_integrable` to each
orbit and unfolds the strong integral definition on integrable tests.

For a finite-dimensional subspace $U$, choose its standard orthonormal basis
and write $v_i$ for the basis vectors in the ambient Hilbert space. Take
$\phi(g)=\sum_i\langle v_i,\rho(g)v_i\rangle$. This is continuous by strong
continuity and bounded by $\sum_i\|v_i\|^2$ by Cauchy–Schwarz and isometry.
If $R(f)$ takes values in $U$, factor it through its codomain restriction to
$U$ and the subspace inclusion. `operatorTrace_finite_compression` reverses
these factors inside the trace, leaving an endomorphism of $U$. The formula
`operatorTrace_eq_sum_diagonal` then gives the sum of the diagonal entries
in the chosen basis. Applying the continuous linear functionals
$\langle v_i,-\rangle$ to the vector integrals proves integrability of the
scalar summands and computes their integrals. The finite sum gives exactly
$\int f\phi$.
