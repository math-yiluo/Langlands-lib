# The dual torus map in norm coordinates

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.5, p. 9, obtain the norm map of tori by duality from an
inclusion of complex dual tori. `DualNormStatement` spells out the
integral maps and the resulting identity on complex points. The
calculation holds for any homomorphism of dual tori.

For based data $D,E$, write $X_D,Y_D$ for the weights and coweights of
$D$, and similarly for $E$. The complex torus `DualNorm.torus D` has
character lattice $Y_D$ and cocharacter lattice $X_D$. For a map
$j:\widehat T_E\to\widehat T_D$, `DualNorm.push` sends $X_E$ to $X_D$
by postcomposition with $j$ and `DualNorm.pull` sends $Y_D$ to $Y_E$ by
precomposition. They are transposes under the integral perfect pairings.
When $j$ is a monomorphism the first map is injective. On complex points
$j$ acts by precomposition with the second map.

For data from geometric pinnings, suppose a torus morphism
$\xi:T_D\to T_E$ has character map `DualNorm.push`. Its cocharacter
map is then `DualNorm.pull`, and the action of $j$ on complex points
in the `dualTorusSections` coordinates is exactly
`TwistedTransferFactor.pullDual ξ`. This identifies the two torus maps
without requiring a choice of splittings of the matrix L-groups.
