# Strict positivity for a parabolic half-sum

`ParabolicRhoStatement` concerns every parabolic pair $P$ of a linear real
reductive group in the conventions of `RealReductive.Parabolic`.
For each positive restricted root $\alpha$ the statement gives a trace dual
$H_\alpha$ with $\rho_P(H_\alpha)>0$. Here
$B(H_\alpha,H)=\alpha(H)$ for the ordinary trace form, and $\rho_P$ counts
root multiplicities. Trace duals are unique by `IsTraceDual.unique`.

For any compact subset $C$ of the complex parameter space and any real
threshold $c$, all sufficiently large integers $j$ satisfy
\[
  \operatorname{Re}(\nu+\eta+4j\rho_P)(H_\alpha)>c
\]
simultaneously for all $\nu\in C$, all purely imaginary $\eta$, all positive
roots and their trace duals. In particular the determinant shifts used with
the opposite intertwining integral exhaust the parameter space uniformly
on such tubes. The application is to the unnormalized intertwining operators
described in Arthur, *On the Fourier transforms of weighted orbital integrals*,
§2, pp. 171–172.

This is a uniform version of `eventually_add_determinantShift` from
`Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylShift`. That module
proves strict positivity for all parabolic pairs by the following argument.
For a nonzero root vector $X$ the commutator
$[X,X^\dagger]$ lies in the Levi algebra. Its split projection represents a
positive multiple of the root for the trace form. By `leviNilradicalTrace_eq`
it suffices to show that the commutator acts with positive trace on the
nilradical. This follows from the adjoint relation for the positive
involution form and the fact that $\operatorname{ad} X$ preserves the
nilradical whereas $\operatorname{ad}(X^\dagger)$ takes $X$ outside it.
