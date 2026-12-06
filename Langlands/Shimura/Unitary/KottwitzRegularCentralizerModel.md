# The regular centralizer algebra of a split chart

`RegularChartAlgebra` is the product of the characteristic-polynomial
algebras of the upper matrices and a copy of the base field for the
similitude multiplier. It is finite over the base field and, when
each characteristic polynomial is separable, finite étale by
`regularChartAlgebra_etale`. The proof uses finiteness and separability
of the factor completions and the finite étale matrix commutant
calculation `regularMatrixCentralizerAlgebra`.

Evaluating the adjoined root at each upper matrix, and leaving the
multiplier coordinate fixed, identifies the algebra with the
commutant of the chart element. This equivalence extends to a
commutative test algebra by base change of the kernel of the
commutator map. Passing to units and using the split point chart
gives the affine test point isomorphisms in
`regularChartCentralizerModel`. Naturality is checked on pure tensors
in the evaluation map and then on units in the chart.

The representing group is the Weil restriction of \(\mathbb G_m\)
from the regular chart algebra. Its finite étale algebra gives a
torus by `isTorus_weilGm_of_etale`.
`regularChartQuasiSplitCentralizer` packages the same torus with
its adjoint quotient and inner action.
