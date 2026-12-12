# Separation of translated traces of unitary representations

`lpUnitaryAction` acts on the Hilbert direct sum of a family of unitary
representations by applying the given group element in each coordinate. It is
a linear isometric equivalence whose inverse uses the inverse group element.

`tsum_matrixCoefficient_block_eq_zero` considers a square-summable pair of
vector families in copies of pairwise inequivalent irreducible unitary
representations. If the sum of their matrix coefficients is zero on the
group, the sum over the copies of any one representation is zero on the
group.

The coordinatewise group action preserves the Hilbert direct sum. The second
vector is orthogonal to the closed span of the orbit of the first vector.
The orthogonal projection onto that span commutes with the action. Its
matrix entries between inequivalent irreducible representations are bounded
intertwiners and hence vanish by Schur's lemma. It follows that truncation to
one representation preserves the closed span. Pairing the second vector with
the truncated orbit yields the claimed sum.

`operatorTrace_comp_eq_zero_of_sum_eq_zero` applies this result to a finite
family of such representations and a trace-class operator \(B_a\) on each
space. If \(\sum_a \operatorname{tr}(\pi_a(g)B_a)=0\) for every \(g\), then each
of these traces vanishes for every \(g\). Factor \(B_a=X_aY_a\) into
Hilbert–Schmidt operators. The diagonal trace formula used in
`OperatorTraceStrongContinuity` expresses each translated trace as the sum of
coefficients \(\langle Y_a^* e_i,\pi_a(g)X_a e_i\rangle\) for a Hilbert basis
\((e_i)\). Both vector families are square-summable, and the finite union of
their basis index sets lets the matrix-coefficient result separate the traces.
