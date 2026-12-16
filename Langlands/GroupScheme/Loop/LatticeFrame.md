# Stalk rank and punctured trivialization of a GL lattice

For $R=A[[t]]$ and $S=A((t))$, `LatticeFrameStatement` requires for
every lattice $L\subseteq S^r$ both the equality of `Module.rankAtStalk`
with $r$ at every prime of $R$ and an $S$-linear equivalence
$S\otimes_R L\simeq S^r$ sending $1\otimes x$ to $x$. In particular the
frame is specified on generators. It does not require $L$ to have a global
disc basis.

The intended comparison comes from localization. The span condition
supplies surjectivity after inverting $t$. Multiplication by $t$ is
injective on the disc even for a nonreduced $A$, so the puncture is dense.
The locally constant rank of a finite projective module can therefore be
read there. This is a statement about the whole disc, including primes
containing $t$.

This is a derived algebraic statement for the lattice model of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §3.1, printed p. 39. The source describes framed torsors on
Noetherian affine tests and gives the lattice identification over a field.
The module formulation here uses `Langlands.GroupScheme.Loop.Lattice`
for arbitrary commutative coefficient rings.
