# Local Gauss factorization for an idempotent

Let \(F\) be a topological field whose points are closed, for instance a Hausdorff topological field, and \(A\) a finite-dimensional unital associative \(F\)-algebra with its module topology and continuous ring operations. Fix an idempotent \(e\) in \(A\). `idempotentLocalGaussFactorization` supplies continuous lower-unipotent, Levi and upper-unipotent coordinates on an open neighborhood of the identity in the unit group. Their product in that order is the original unit.

For a unit \(g\) near the identity, the element \(w=ege+1-e\) is invertible because the unit locus of \(A\) is open and \(w=1\) at the identity. Openness of the unit locus uses the separation hypothesis on \(F\). Define the lower-corner coordinate to be \(z=(1-e)gw^{-1}e\). The identity \(we=ege\) implies \(zge=(1-e)ge\). Since \(z\) is in the lower corner, \(z^2=0\), so multiplication by \((1+z)^{-1}=1-z\) kills the lower corner of \(g\). The inverse of `parabolicUnitsHomeomorph` gives the Levi and upper-unipotent coordinates of \((1-z)g\). Inversion on the unit group and the corner projection give continuity of the lower coordinate.

This supplies the two-block factorization used for the Lie algebra counterpart of the compact open averages in Harish-Chandra, *Harmonic Analysis on Reductive p-adic Groups*, Part VIII §8, Theorem 20 and Lemma 53.
