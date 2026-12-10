# Compact standardization using Langlands decomposition

`ParabolicStandardizationFromDecompositionStatement` derives compact
standardization relative to a prescribed minimal pair from the Langlands
decomposition for groups of inner type. Standard position consists of split
inclusion and reverse inclusion of the parabolic subgroups.

The proof uses `parabolicClosedChamberConjugation` to place the regular element
and split subspace. On a positive root space of the minimal pair, the larger
pair's regular element has a nonnegative adjoint eigenvalue. The zero and
positive eigenspaces lie in its parabolic subalgebra by `ParabolicOpenChamber`.

To pass to groups, the proof uses the contraction description of the parabolic
subalgebra in `CentralizerRealReductiveProof`. For a vector in that subalgebra,
inverse powers of the regular unit conjugate it to a limit in the zero root
space. Its exponential therefore factors into the exponential of this limit
in the Levi and an element contracted to the identity. This puts the
exponential in the induction subgroup. Split inclusion gives reverse
inclusion of the Levi subgroups, and the argument with exponentials puts the
minimal nilradical subgroup in the larger induction subgroup. The equality
from `LanglandsDecompositionStatement` turns this into the required inclusion
of parabolic subgroups.
