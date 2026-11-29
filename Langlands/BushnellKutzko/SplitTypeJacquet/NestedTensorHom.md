# Tensor intertwiners on subgroups of a common overgroup

Let \(P,J\) be finite-index subgroups of \(\Gamma\), all given as subgroups
of \(G\). Suppose the coinductions to \(\Gamma\) of \(\kappa\) on \(P\)
and \(\sigma\) on \(J\) are equivalent. For a representation \(\xi\) of
\(\Gamma\) and a representation \(\pi\) of \(G\),
`nestedTensorHomEquiv` identifies the \(P\)-intertwiners from
\(\kappa\otimes\xi|_P\) to \(\pi|_P\) with the corresponding
\(J\)-intertwiners from \(\sigma\otimes\xi|_J\) to \(\pi|_J\).
The proof applies `coinducedTensorHomEquiv` between the pullbacks along
`Subgroup.subgroupOfEquivOfLe`. These pullbacks leave each underlying linear
map unchanged and transport its equivariance equation.

`tprod_twist_right_eq` moves a scalar character twist from the right tensor
factor to the left one by the balancing relation of the tensor product.

`nestedTwistedTensorHomEquiv` takes a scalar character of a group \(D\)
and homomorphisms \(\delta_\Gamma:\Gamma\to D\) and \(\delta_P:P\to D\)
with the supplied equation
\(\delta_\Gamma|_P=\delta_P\). It applies the coinduction comparison with
the resulting twist on \(\xi\). Tensor balancing moves that twist to the
first factor on each subgroup, using the inclusion \(J\le\Gamma\) for
the restriction to \(J\).

The proof of (8.3.5) in Bushnell and Kutzko, *The admissible dual of GL(N)
via compact open subgroups* (1993), printed p. 296 (PDF p. 308), compares
inductions to a common overgroup after extending the finite factor to that
group. `nestedTensorHomEquiv` gives the corresponding linear Hom comparison
from a supplied coinduction equivalence. The transfer of a scalar character
across the tensor product is a further algebraic step used by
`nestedTwistedTensorHomEquiv`. Literature ID
`bushnell-kutzko-1993-admissible-dual-gln`, SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`.
