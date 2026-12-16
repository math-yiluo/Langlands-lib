# Symmetric exhaustion of GL lattices

Write $D=A[[t]]^r$ and let $L$ be a finite projective $A[[t]]$-submodule
spanning $A((t))^r$. `LatticeBoundsStatement` asks for some $N$ with
$t^N D\subseteq L\subseteq t^{-N}D$. It also asks that these subsets of
lattices increase with $N$. The bound may depend on $L$.

The two finite collections of denominators come from the coordinates of
disc generators of $L$ and the expressions of the standard columns in its
Laurent span. This explains why one integer suffices even for arbitrary
coefficient rings. The statement concerns exhaustion on objects.

This is a derived algebraic statement for the lattice model of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §3.1, printed p. 39. The source describes framed torsors on
Noetherian affine tests and gives the lattice identification over a field.
The module formulation here uses `Langlands.GroupScheme.Loop.Lattice`
for arbitrary commutative coefficient rings.
