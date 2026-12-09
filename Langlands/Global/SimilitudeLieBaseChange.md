# The similitude Lie algebra under scalar extension

The Lie algebra of a rational similitude group consists of the \(X\) for which \(X+\sigma(X)\) lies in the scalar line. Quotienting the map \(X\mapsto X+\sigma(X)\) by this line expresses the Lie algebra as a kernel. Scalar extension preserves the scalar line and the kernel by flatness over \(\mathbf Q\). `lieBaseChangeEquiv` uses this description to identify the scalar extension with the Lie algebra of the extended involution.

At finite adeles, the closure of an integral congruence Lie lattice in the Lie algebra maps onto its closure in the ambient algebra. In an integral lattice basis, completion is the span with integral adelic coefficients by `completedIntegralLattice_eq_adelicIntegralSpan` and `closure_intSpan_diagonal`. The scalar-extended inclusion carries each basis vector to its image and commutes with the integral adelic linear combinations.
