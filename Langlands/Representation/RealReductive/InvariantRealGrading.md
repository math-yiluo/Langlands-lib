# An invariant grading operator

`RealGrading.nonnegativePart` is the sum of the eigenspaces of a complex
linear operator for nonnegative real eigenvalues. Suppose $T$ in a
finite-dimensional complex Lie algebra acts by an adjoint operator $A$
whose real eigenspaces span. Suppose a Lie automorphism $g$ preserves the
nonnegative part in both directions, and the vectors $g^nT$ commute
pairwise for all natural numbers $n$. Then `RealGrading.exists_invariant`
constructs $S$ with a real weight basis for $\operatorname{ad} S$, such
that this operator commutes with $g$ and its kernel is contained in
$\ker A$. This linear algebra argument supplies a grading suitable for
`inner_of_graded_inclusion` when the given grading determines a parabolic
subalgebra stabilized by $g$.

Write $A_n=\operatorname{ad}(g^n T)$. These operators commute and are
conjugate to $A$ by $g^n$. `simultaneous_basis` obtains a common eigenbasis
by spanning with simultaneous generalized eigenspaces and using
semisimplicity to replace them by eigenspaces. Independence of distinct
eigenspaces shows that every weight is real. The diagonal entries of each
$A_n$ belong to the finite spectrum of $A$, so two of the diagonal
operators agree. Conjugating back gives $A_p=A_0$ for some positive $p$.

Take $S=\sum_{n=0}^{p-1}g^n T$. Conjugating the sum of adjoint operators
shifts the indices one step and preserves the sum by periodicity. On each
common eigenvector the weight of $A_n$ is nonnegative exactly when the
vector pulled back by $g^n$ belongs to the nonnegative part of $A$. Since
$g$ preserves that subspace in both directions, the weights on each such
vector are either all negative or all nonnegative. A zero sum of weights
therefore implies a zero initial weight. Applying this implication to the
basis coordinates gives the asserted inclusion of kernels.
