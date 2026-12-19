# Quantitative bounds for continuous kernels with operator values

`continuousOperatorKernelCLM` takes a continuous kernel $B$ on $X\times X$
with values in the bounded operators on $E$ to the integral operator on
$L^2(X,E)$. Here $X$ is compact with a Borel probability measure, $E$ is a
complex Hilbert space and either $X$ or $E$ has a countable base. The map
is complex linear by integration and bounded for the uniform kernel norm
by the norm estimate in `continuousOperatorKernelProfile` followed by the
continuous map to $L^2$.

The estimates extend the row argument of
`ContinuousOperatorKernelHilbertSchmidt` to varying bounds.
`l2_operator_basis_bound` treats an operator $A$ into vector-valued $L^2$
on any measure space, given by maps $k(x)$ on each input almost everywhere.
If every finite sum of $\|k(x)d_j\|^2$ over basis vectors is bounded almost
everywhere by an integrable $g(x)$, then the sum of $\|A d_j\|^2$ is
bounded by the integral of $g$. The proof integrates the finite sums and
uses their common bound to obtain summability.

`continuousOperatorKernel_basis_bound` assumes this type of square-sum
bound $g(x,y)$ on the adjoints $B(x,y)^*$ for each $x$, with integrable
rows and integrable inner integral. Apply the evaluation bound to the
adjoint of each row, whose representative is given by
`continuousOperatorKernelRow_adjoint`. Equality of the two product traces
transfers the bound to the original row. A second application gives a
Hilbert–Schmidt integral operator with squared Hilbert–Schmidt norm at most
$\int_X\int_X g(x,y)\,dy\,dx$.
`continuousOperatorKernel_hilbertSchmidt_le` specializes to a uniform
bound $g=C^2$ and gives norm at most $C$ for $C\ge 0$.
