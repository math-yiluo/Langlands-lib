# Matching on the endoscopic twisted space

`SpaceNormStatement` compares the geometric correspondence of Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.1.7–8, pp. 10–12, with `TwistedTransferFactor.classImage`. Work over an
algebraically closed extension $k/F$ of characteristic zero with affine
groups, the source locally of finite type. Fix a geometric norm chart $N$
with source twist extended from $F$, a central restriction of its torus map,
and an `EndoscopicSpace` induced by that restriction.

Write $i,j$ for the two torus inclusions, $f$ for the chart map, and
$[h,\bar e]$ for a point of the contracted product. For a target point $b$,
`SpaceNorm.image` consists of the source points $a$ obtained by independently
conjugating the two entries of a pair
$$
  (i(t)e,\ [j(f(t)),\bar e])
$$
to $(a,b)$. Here $e$ runs over the actual source origins preserving the
chosen pinning, $\bar e$ is its class under central conjugation, and $t$
runs over the source torus. `Independent` says that replacing $e$ by any
other such origin admits a new $t$ giving both original entries exactly.
This expresses the central change of representative in I.1.8 with pinning
fixed.

There is a unique bijection $\varphi$ from the geometric target chart to the
contracted product satisfying `Coordinates` and the indicated conditional
class property. It sends $g e'_N$ to $[g,\bar e_N]$, respects both actions
and conjugation, and identifies the image of $\varphi(b)$ with the KS image
of $b$. Thus it uses the two chart origins in corresponding positions.

Under `N.WeylCompatibility`, `ClassMap` says that the union of these images
is exactly the semisimple source locus. An image is nonempty exactly for
semisimple target points, is constant on target conjugacy classes and,
when nonempty, is one full source conjugacy class. Semisimplicity means
preserving a Borel pair, tested on the target in the coordinates $\varphi$.
Relative strong regularity in the KS sense is equivalent to geometric
strong regularity of each matching source point, using the full stabilizer.
These geometric assertions give no surjectivity on rational points and
make no claim about the rational diagrams of I.1.10.
