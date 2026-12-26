# Constructing compatible torus coordinates

`splitBCTorus` proves `SplitBCTorusStatement` for the p-adic central character calculation in AGIKMS v3, Appendix A.6, Lemma A.6.1. The archimedean application is separate.

First apply `LieKolchin.exists_triangularizing_cyclic` to the integral powers of a complex invertible matrix $A$. The resulting mutually inverse matrices conjugate $A$ to an upper triangular matrix $U$. Its diagonal entries are nonzero since their product is the determinant of $U$.

`GLBlocks.torus_of_blocks` applies this construction independently to a matrix in each block. The map from pairs consisting of a cut and a column index to their slot is injective by uniqueness of the interval and injectivity within each interval. Extend the diagonal entries along this injection, using the given evaluation $t_0$ on axes outside the image. Every residual axis lies outside the image. The resulting unit values $a_i$ define an additive homomorphism to the additive form of $\mathbb C^\times$ by $x\mapsto\prod_i a_i^{x_i}$, with the required values on the axes.

The restrictions of any two coordinate axes in the same cut interval coincide as functions on the split centre, and both vanish off that centre under the convention of `ClassicalWeight.restrict`. The positive weight parameter at the first axis of each block therefore works on the whole interval. Use these parameters at $(w,1)$ as the matrices in `torus_of_blocks`. The resulting triangular forms and conjugations give `GLBlocks.Coordinates` by its `upper` and `conj` constructors. Applying `splitBCOccurrences` now proves the last assertion.
