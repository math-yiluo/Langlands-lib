# The projective quotient criterion for bounded GL lattices

Put $R=A[[t]]$ and $D=R^r$. For an $R$-submodule $L$ satisfying
$t^N D\subseteq L\subseteq t^{-N}D$, `LatticeCriterionStatement` equates
`IsLattice L` with projectivity over $A$ of the quotient of the block of
coefficients in degrees $[-N,N)$ by the image of $L$. The image is
`Lattice.truncate N L`. The ambient block is finite free, so its quotient
is automatically finite. There is no constancy requirement on its rank.
The statement includes disconnected and nonreduced coefficient rings.

Here is the algebra behind this formulation. Shifting by $t^N$ gives a
submodule $M\subseteq D$ containing $t^{2N}D$. The displayed block
quotient models $Q=D/M$. If $M$ is finite projective, then
$M/t^{2N}M$ is finite projective over $A$. The map $Q\to M/t^{2N}M$
induced by multiplication by $t^{2N}$ admits an $A$-linear retraction.
One lifts from $M/t^{2N}M$ to $M$, includes into $D$, discards the first
$2N$ coefficients, and reduces the resulting column modulo $M$. Changing
the lift changes the column by an element of $M$.

Conversely, for $Q$ projective over $A$, multiplication by $t$ on $Q$
is nilpotent. The difference between the variable and this nilpotent
endomorphism gives a two-term resolution of $Q$ on $R\otimes_A Q$.
Comparing with $M\to D\to Q$ explains the projectivity condition on $M$.
The Lean file states the equivalence. It does not include this proof.

This is a derived algebraic statement for the lattice model of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §3.1, printed p. 39. The source describes framed torsors on
Noetherian affine tests and gives the lattice identification over a field.
The module formulation here uses `Langlands.GroupScheme.Loop.Lattice`
for arbitrary commutative coefficient rings.
