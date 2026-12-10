# Contraction by the rotation of the first block

Let \(F\) be a nonarchimedean local field, and let \(I\) be the standard
Iwahori of \(\mathrm{GL}_{m+2}(F)\). Write \(\zeta\) for its rotation defined
by a uniformizer \(\varpi\) of the ring of integers of \(F\), and \(s\) for
the permutation matrix that exchanges the last two coordinates.
`StandardIwahoriMirabolicContractionStatement` says that \(s\zeta\) is an
Iwahori contraction for the standard parabolic of shape \((m+1,1)\).

The proof uses the weighted permutation matrix of \(\zeta\) to check that
\(s\zeta\) rotates the first block and acts as the identity on the last
coordinate. Inverse conjugation preserves the Levi and opposite radical
intersections with \(I\) because their entries in the penultimate row and
last column vanish. This entry is the residue-field obstruction to conjugation
by \(s\) preserving \(I\), by `mem_conjIntersection_simple_iff`. For the upper
radical, first conjugate by \(\zeta\). The same entry vanishes because
conjugation by \(s\zeta\) preserves the upper radical.

The \((m+1)\)-st power of \(s\zeta\) is the block scalar \((\varpi,1)\).
The inequality \(\lvert\varpi\rvert_F<1\) gives strict contraction along the
upper radical. The scalar contraction lemmas give exhaustion of the upper
radical and uniform inverse contraction on the compact opposite intersection.
The Iwahori factorization is `standardIwahoriBlockFactorization`. Together
these calculations give the hypotheses of `Jacquet.IsIwahoriContraction`
for a rotation followed by one adjacent transposition.
