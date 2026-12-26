# Testing a product of nonstandard transports

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.5.6 (4)–(5) and the theorem on pp. 698–699, the comparison
at $V$ uses the tensor product of local maps on distributions. See
also VII.9.1 (1)–(2), p. 923. `NonstandardTensorStatement` gives
an algebraic test criterion for this operation.

For each $v$ take a subspace $M_v$ of the complex dual of a test
quotient $Q_v$, with projection $q_v$ from the original test space.
The linear form `productEvaluation` is characterized by
\[
 \left\langle\bigotimes_v d_v,(f_v)_v\right\rangle
   =\prod_v d_v(q_v(f_v)).
\]
It uses `PiTensorProduct.dualDistrib` and the inclusions of the
subspaces. In the application the quotients are stable test quotients
and one takes distributions supported on the nilpotent cones with
the local measures fixed.

These evaluations separate elements of the algebraic tensor product
for any finite index set. No finite-dimensionality of the local spaces
is required. Suppose now that every test on the second side has a
matching test on the first side, and that local linear maps $j_v$
preserve the evaluation pairing on matching tests. Then
\[
 \left(\bigotimes_v j_v\right)x=y
 \quad\Longleftrightarrow\quad
 \langle x,f\rangle=\langle y,g\rangle
 \quad\text{for all componentwise matching families }f,g.
\]
This implication in each direction concerns tensors already given
in the indicated spaces. Realizing a global distribution as such a
tensor is a separate question.
