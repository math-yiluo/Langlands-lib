# Combining the geometric inversion arguments

This is a scalar calculation for the geometric part of the torus term
in Mœglin–Waldspurger I.6.3(13), after the type three change of splitting.
Write $z$ for the semisimple norm, $a,b$ for the group and Lie denominators,
$l$ for the differential scale and $m$ for multipliability. The calculation
uses the norm coroot as coordinate. The group argument is $a$ or $a^2$
according as $m$ is false or true. The Lie argument at $z=1$ is respectively
$b$ or $b^2$. It is $b$ at $z=-1$ for a multipliable root and $1$ in all
other cases.

`residual_eq` identifies the auxiliary lift for the ordinary or doubled
root factor with `residual`, using $lb$ in the differential. `residual_opp`
calculates the change on reversing a root. Replacing $(z,a,b)$ by
$(z^{-1},-a,-b)$ divides the auxiliary argument by $z$.

For a multipliable root, `Adapted` takes $a=c\,lb$ at the signs and
$a=c(z-z^{-1})$ elsewhere. Here $c$ allows for the adjustment in the
squared case. For an ordinary root there is no condition on $a$ beyond
nonvanishing. `denominator` uses a supplied signed unit at the signs and
the antisymmetric difference elsewhere. The latter is nonzero by the
factorization of $z^2-1$. This construction preserves the sign under the
involution and gives adapted data after scaling.

`combine` multiplies the group argument by the auxiliary argument to the
power $+1$ for ordinary roots and $-1$ for multipliable roots, then divides
by the Lie argument. Substitution in the three cases gives the following
values, with no dependence on the initial signed unit.

| Root | $z=1$ | $z=-1$ | Other values |
| --- | --- | --- | --- |
| Ordinary | $l$ | $-2$ | $z-1$ |
| Multipliable | $c^2 l^2/2$ | $-c^2l$ | $c^2(z-z^{-1})^2/(z+1)$ |

The scalar parameter and the adapted condition transport along field embeddings.
