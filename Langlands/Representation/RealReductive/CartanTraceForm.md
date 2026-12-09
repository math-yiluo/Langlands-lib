# The trace form on Cartan subalgebras

`lieAlgebraTraceForm` is the bilinear form \((X,Y)\mapsto \operatorname{Tr}(L_{XY})\)
for the left regular representation of the ambient associative algebra.
It is a symmetric invariant form on the Lie algebra. The construction uses
the positive involution in the definition of a linear real reductive group
in Wallach, *Real Reductive Groups I* (1988), §2.1, pp. 39–42.

The form separates vectors on the full Lie algebra because it pairs
each nonzero \(X\) positively with \(X^\dagger\).
The zero generalized weight space for the adjoint action of a Cartan
subalgebra is that subalgebra itself. Invariance makes the zero generalized
weight space orthogonal to its positive Fitting complement. It follows
that the trace form also separates vectors on the Cartan subalgebra.

The Cartan is nilpotent, and a nilpotent Lie algebra with a representation
whose trace form is nondegenerate is abelian by
`LieModule.isLieAbelian_of_ker_traceForm_eq_bot`. Applying this to left
multiplication gives `isLieAbelian_of_isCartanSubalgebra` and hence
`commute_of_mem_cartan` in the ambient associative algebra. The conclusion
is the Lie algebra abelianness in Wallach, §2.3, pp. 56–57.

If \(X\) in the Cartan is nilpotent in the ambient algebra, then \(XY\) is
nilpotent for every \(Y\) in the Cartan, since \(X\) commutes with \(Y\).
Its left multiplication has trace zero, so separation on the Cartan gives
`eq_zero_of_isNilpotent_mem_cartan`.
