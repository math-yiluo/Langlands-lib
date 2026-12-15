# Passing Jacquet product identities to smooth sections

`KPUnitaryAverageEvaluation j S L` expresses the following local test for a scalar
functional on sections in the submodule $S$. For each section $f$ in $S$ and
complex place $v$, there is a continuous function $u$ on $U(r)$ with $u(1)=L(f)$.
Every continuous weight $w$ gives a right average of $f$ in $S$ via the lift at
$v$, and its value under $L$ is the integral of $w u$ for the compact matrix Haar
measure. The test is stable under scalar multiplication. Linearity of $L$ is not
assumed.

This internal criterion is motivated by the simultaneous convergence of right
averages and Jacquet values in `kpComplexJacquetApproximation_succ`.
`KPUnitaryAverageEvaluation.transfer` fixes positive rank, weights, a finite
factor, entire Jacquet continuations and two tuples of parameters $s,z$.
Suppose that, for every tuple of compact-finite flat families $F_v$ and every
section in $S$ factoring with those families at $s$ and the given finite factor,
$$L(f)=a\prod_v J_v(z_v)(F_v(z_v)).$$
Then the same identity holds for smooth flat families.

The proof inducts on the finite set of places allowed to have arbitrary smooth
factors. At one such place, `IsKPComplexSectionFactorization.average` computes
the new tensor by pulling the other factors outside the integral. The kernels
from the approximation lemma make this factor compact-finite. Apply the induction
hypothesis and pass to the limit. The left side converges by the test at $u$,
and the right side by convergence of the local Jacquet values, identified with
those of $J_v$ by uniqueness from the dominant chamber.

For use in the compact-finite case, `IsKPComplexSectionFactorization.isInfiniteCompactFinite`
shows that a genuine factored section with compact-finite factors is itself
compact-finite at infinity when the lifts split the projections. If the product
of the factors is nonzero somewhere, the section is a scalar multiple of the
replacement in `kpReplaceComplexFactors_compactFinite`. Otherwise it vanishes by
the finite and infinite decomposition.
