# Refining the signs of an integral parabolic direction

For two integral forms $m,d$ on the character lattice, `refineDirection`
is $cm+d$ with
$$
c=1+\sum_{a\in D.I} |d(\alpha_a)|.
$$
For each root with $m(\alpha_a)\ne 0$, integrality implies
$|cm(\alpha_a)|\ge c>|d(\alpha_a)|$, so its sign survives. On the
remaining roots, $d$ determines the sign. `refineDirection_signs` gives
the two tests for vanishing and nonnegativity, including the case that
both forms vanish. The sum defining `rootMultiplier` also works for an
empty root set.

For a rational parabolic $J$ of a chart with root set $R$, write $T$ for
the Levi roots and $q$ for the parabolic roots. The lemma
`Inherited.Parabolic.exists_signed_direction` produces an invariant form
$m$ with zero set $T$ and nonnegative set $q$ on $R$. It takes a defining
cocharacter from `Chart.Restricts.exists_direction`. The zero set follows
from the Levi centralizer criterion. To detect the nonnegative set, apply
the two descriptions of the Lie algebra of the parabolic to the vector
supported at a single root with coordinate one.

Given an invariant integral form $d$ matching the signs of a flat point
$h$ on $T$, `Inherited.Parabolic.exists_faceDirection` applies this
refinement to obtain an invariant integral form with zero set `faceLevi`
and nonnegative set `faceRoots`. Thus the new parabolic roots retain
$q\setminus T$ and add exactly the nonnegative roots of $T$ for $h$.
This is an integral realization of the sign rule for the face parabolics
in Waldspurger, *Endoscopie et changement de caractéristique*, C, §§4.7
and 5.3. It takes $d$ as an input.
