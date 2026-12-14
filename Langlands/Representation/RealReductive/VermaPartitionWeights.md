# The partition character of a Verma module

Consider the Verma quotient in `CartanVermaModule` for a sorted weight basis
$B$ and an abelian Cartan subalgebra $H$. Write the basis weights as
$F(\alpha_i)$ in a linear parametrization $F$ of weights on $H$. For highest
weight $F(\mu)$, `monomialWeight` assigns to the PBW exponent $e$ the weight

$$F\left(\mu+\sum_i e_i\alpha_i\right).$$

`verma_weight_apply` gives its eigenvalue equation for the Lie action
obtained by restricting the enveloping action to the generators. This is
`highestWeightVermaBasis_weight` with the sum transported through $F$.

Suppose $F$ is injective and the indices of negative real weight at the
chamber element $X$ label a set $P$ bijectively. `verma_partition_formula`
proves that the weight space at $F(\chi)$ is finite dimensional and that its
dimension counts multiset partitions of $\chi-\mu$ using $P$. The functional
$\alpha\mapsto-\operatorname{Re}(F(\alpha)(X))$ is strictly positive on $P$,
so these partitions form a finite set. Injectivity reduces the weight equation
to the prescribed total of the exponents. `exponentPartitionEquiv` now
identifies the fibre of the basis weight function with the partitions, and
`finite_weight_fibre` computes the dimension. The parametrization allows the
calculation to use roots on a real Cartan after complex-linear extension.
