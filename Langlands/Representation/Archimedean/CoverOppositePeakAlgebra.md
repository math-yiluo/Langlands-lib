# A complementary subalgebra for the opposite contraction

Let \(q=\exp H\), where \(H\) is the self-adjoint regular split element
of a parabolic pair. The algebra of elements whose inverse conjugation
iterates have a limit is `convergentConjugationSubalgebra q`. Closure
under addition and multiplication follows from continuity of the
algebra operations. Scalars and elements commuting with \(q\) have
constant iterates.

The proof of `isCompl_oppositeContraction_convergentConjugation` applies
the finite-dimensional spectral theorem to \(x\mapsto Hx-xH\). Left and
right multiplication by \(H\) are symmetric for the positive trace
form of the involution. Conjugation by \(\exp(sH)\) on an eigenvector
of eigenvalue \(\mu\) is multiplication by \(e^{s\mu}\). The negative
eigenspaces lie in the opposite contraction space. On the nonnegative
eigenspaces the inverse conjugations converge.

For orthogonality, positive iterates of one vector paired with inverse
iterates of the other give a constant trace pairing, by
self-adjointness of conjugation. This pairing tends to zero when the
first vector contracts and the second converges. Positive definiteness
then gives trivial intersection.

This is the ambient algebra decomposition used to study the compact
coordinate of the opposite cell. It extends the split contraction
argument in Bernstein and Krötz, *Smooth Fréchet Globalizations of
Harish-Chandra Modules*, §12.1.4, to conjugation on the ambient algebra.
