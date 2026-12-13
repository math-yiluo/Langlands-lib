# Detecting isotypy by compact averages

`isRightTranslationIsotypic_of_compactAverage` applies the separation criterion
from `Langlands.Representation.Smooth.IsotypicSeparation` to two spaces of
functions on a group $X$. Both $W_0\subseteq W$ are stable under right
translation along $j:G\to X$. Every vector of $W$ is fixed by all elements of
some neighborhood of the identity in $G$. A compact subgroup $B$ of $X$
commutes with $j(G)$, and each orbit function $b\mapsto x(yb)$ is continuous
for $x\in W$. Assume that averaging against each continuous finite weight on
$B$ takes $W$ into $W_0$ for the given finite Haar measure.

If $W_0$ is isotypic of an admissible irreducible type $\rho$, then so is
$W$. This is a criterion for the passage from compact-finite to smooth
residues at a finite place. The proof uses the algebraic representations
`translationOn` on the two subspaces. Smoothness of the larger one follows
from the neighborhood condition, and the smaller one supplies a nonzero vector.

Each weighted average defines an intertwiner $T:W\to W_0$. Linearity follows
from continuity on compact orbits and linearity of the integral. Commutation
of the two group actions gives equivariance. If all intertwiners $W\to\rho$
kill $x$, then every intertwiner $W_0\to\rho$ kills $Tx$. Isotypy of $W_0$
therefore gives $Tx=0$. At each $y\in X$, the continuous function
$b\mapsto x(yb)$ pairs to zero with every finite weight. By
`Analysis.CompactHeightAverage.eq_of_finiteWeights` it vanishes, in particular
at the identity. Thus the maps $W\to\rho$ separate vectors, and the smooth
separation criterion gives the required spanning by maps in the other direction.
