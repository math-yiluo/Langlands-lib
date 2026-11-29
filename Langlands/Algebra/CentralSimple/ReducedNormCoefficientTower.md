# The reduced norm in a coefficient tower

For a central simple `K`-algebra `A`, a field extension `L/K` and a
commutative `L`-algebra `R`, `coefficientTowerEquiv` identifies
\(R\otimes_L(L\otimes_K A)\) with \(R\otimes_K A\).
`reducedNorm_coefficientTowerEquiv` identifies the norm of the
scalar-extended algebra with the original reduced norm on each such `R`.
The tensor identification commutes with homomorphisms of the test
algebras.

To compare norms, tensor `R` over `L` with an algebraic closure of `L`.
This map of test algebras is injective. On that larger ring both norms are
determinants in the same matrix chart, with the tensor associativity
isomorphism carrying one chart to the other. Comparison on pure tensors
and additivity identify the two matrix maps. The proof uses the
coefficient-level determinant formula
`Langlands.CentralSimple.reducedNorm_eq_det_fintype` and naturality of the
reduced norm.
