# Completion and continuity of the Hilbert restricted product

`restrictedHilbert` proves `RestrictedHilbertStatement` by applying `Langlands.Analysis.PositiveKernel` to tuples of local vectors equal to their reference vectors away from a finite set.

The kernel is the product of all the local inner products. For two tuples, take the union of their exceptional sets. The product on that finite set gives the kernel and shows Hermitian symmetry. For positivity, a finitely supported linear combination involves only finitely many tuples. Take the union of all their exceptional sets. The kernel on the support is a Gram matrix in a finite tensor product, constructed by adjoining one tensor factor at a time. At the empty set a fixed unit vector in any one factor represents the constant kernel. `kernelForm_inner` now gives positivity from a squared norm.

Complete the kernel space. The elementary vectors have the prescribed inner products and dense span. Local norm preservation gives preservation of each local inner product, so the simultaneous action induces isometries of the completion. The group laws hold on elementary vectors and extend by density.

Near a fixed group element a common finite set suffices to compute an elementary matrix coefficient by the hypothesis on the reference vectors. This gives continuity by a finite product of continuous functions. Expressing the squared distance of two orbit vectors in terms of the real part of their inner product gives norm continuity on elementary orbits. The contraction bound and dense span then give joint continuity by `TemperedComponent.isContinuousRepresentation_of_dense`.
