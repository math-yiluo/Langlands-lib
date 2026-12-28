# Testing a sequence in a family of finite type

`HasHolomorphicSamples` means that there are points $z_n$ converging inside
one open coordinate domain such that, for every sequence of continuous
complex-linear functionals $\psi_j$, the matrix $\psi_j(f_n)$ has
`HasHolomorphicRows` at the points $z_n$. The same domain and points work
for all choices of tests.

`IsFiniteTypeOn.hasHolomorphicSamples` applies on a finite-dimensional
complex manifold. Suppose $A$ is of finite type on an open neighborhood
of $p$, the points $x_n$ tend to $p$, and eventually $f_n\in A(x_n)$.
Then a tail of the vectors has holomorphic samples.

## Derivation

This follows from `IsFiniteTypeOn` and the chart formula
`differentiableOn_comp_chartAt_symm`. Pass to a tail lying in the chart
at $p$ and in the given open set, on which the membership condition also
holds. Write $f_n=B(x_n)u_n$ for the finite-dimensional operator family
provided by finite type. For each $j$ take as tuple the scalar functions
$\psi_j(B(x)e_k)$ in the chart, evaluated on the standard basis vectors.
They are holomorphic by weak holomorphy of the operator family. The
linear form in row $n$ uses the coefficients of $u_n$, by
`clm_apply_eq_sum_mul`. No bounds on the chosen vectors $u_n$ are required.
