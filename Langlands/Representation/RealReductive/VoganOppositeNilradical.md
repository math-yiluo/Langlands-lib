# An invariant complement to a theta-stable parabolic

For a theta-stable parabolic $Q$, `oppositeNilradical` sums the strictly
negative eigenspaces of the grading element $T=iZ$ used in `Q.compactGrading`.
This construction is internal to the compact grading description. The positive
part for $-T$ is an ideal of its nonnegative Lie algebra, so it is a Lie
subalgebra. It is disjoint from the nonnegative part for $T$, which equals
$Q$ by `grading_nonnegative`. The two spaces span the ambient algebra since
every real eigenspace belongs to one of the two parts and `grading_span`
gives the full sum. This proves `isCompl_oppositeNilradical`.

Conjugation for the real form exchanges these negative spaces with the positive
spaces for $T$, since it carries brackets with $T$ to brackets with $-T$ and
preserves real eigenvalues. The positive sum is the ambient nilradical by the
compact grading hypothesis. Conjugation commutes with real adjoint actions,
so `ad_mem_nilradical` implies invariance of the opposite nilradical under the
compact Levi. `envelopingAdjoint_opposite` extends the equivariance of the
inclusion to enveloping algebras by checking the identity on generators.
