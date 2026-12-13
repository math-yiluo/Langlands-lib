# Regular forward rays in a Cartan chamber

This gives a geometric ingredient for growth estimates of the kind used
in Knapp, *Representation Theory of Semisimple Groups* (1986), proof of
Theorem 12.6, printed pp. 434–436. It derives the regularity of nearby rays
from the Cartan discriminant product.

Suppose the zero group is the full group. On a θ-stable Cartan, the
regularity of $k\exp x$ is equivalent to
$\xi_α(k)\exp(α(x))\ne 1$ for every root. This follows by choosing a
positive system, pairing opposite roots in the discriminant and using the
root character formula for the exponential. In particular at a regular
$k\exp d$ no real root fixed by $k$ vanishes on the split direction $d$.

Assume now that $k$ belongs to the maximal compact subgroup. Let $Y$ be
a split direction nonnegative on all fixed real roots positive at $d$.
`exists_regular_chamberRay` gives, inside any neighborhood of zero in the
full real Cartan, a nonempty open set of $x$ for which
$k\exp d\exp(x+tY)$ is regular for all real $t\ge 0$.

`IsChamberBasePoint` imposes two open conditions. For roots other than
fixed real roots the phase $\xi_α(k)\exp(i\operatorname{Im} α(x))$ must
differ from one. The positive fixed real roots must stay positive at
$d+x$. To find such points near zero, choose one vector on which every
nonreal root has nonzero imaginary part by finite hyperplane avoidance.
Along sufficiently small positive multiples, any previously trivial phase
of a nonreal root becomes nontrivial, since a nonzero argument of norm
less than $2π$ cannot exponentiate to one. The other strict conditions
persist by continuity.

Root values on the split part are real, so moving in that part leaves
all phases unchanged. Root characters of $k$ have modulus one. Thus the
phase condition prevents a factor from vanishing for the entire ray.
For fixed real roots, the inequalities on $Y$ preserve strict positivity,
and negation treats negative roots. These arguments prove regularity
without a growth assumption on the character.
