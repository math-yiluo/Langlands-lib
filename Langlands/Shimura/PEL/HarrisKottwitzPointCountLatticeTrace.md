# The trace of the torsion reductions of a Harris coefficient lattice

The local coefficient trace in the Harris point count uses the inverse
limit of torsion modules. The lattice comparison here gives the algebraic
step from evaluation on those modules to the characteristic-zero trace
in Kottwitz, *Points on some Shimura varieties over finite fields*,
J. Amer. Math. Soc. 5 (1992), §16, pp. 433–434.

`successorReductionEndomorphism` applies an integral endomorphism to
the reductions modulo the positive powers of the maximal ideal.
Completion identifies the inverse limit of these reductions with the
original complete module. Restricting the tower to positive powers
preserves this limit, and naturality of the quotient maps identifies
the induced endomorphism. Scalar extension carries the identification
to the coefficient field.

`lambdaTrace_eq_of_latticeEvaluation` applies this comparison when
evaluation conjugates the torsion endomorphism to the reductions of a
lattice endomorphism. A lattice basis extends to a basis of the ambient
representation, so the trace after scalar extension is the trace of
the stated ambient map. Any scale present in the lattice map is also
present in that ambient map.
