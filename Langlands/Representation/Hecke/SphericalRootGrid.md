# A regular point and integral affine root coordinates

`RootGrid Ψ x` describes an affine root system whose derivatives are nonempty
and reduced, with every integral level of each derivative present relative to
$x$ and no other levels. `Sector.nonempty` chooses a base of the derivative
pairing and applies `exists_simple_list` to its dual. The resulting sum of
simple coroots $v$ pairs to two with each simple root and to at least two
with each positive root, by induction on addition of simple roots. In
particular $v$ is nonzero. Dividing $v$ by one plus an upper bound for all
root evaluations yields $d$ with $0<a(d)<1$ for every positive derivative $a$.

The affine root $y\mapsto a(y-x)-n$ has the derivative pairing's coroot.
Indeed, reflecting another affine root in this one preserves the set of
derivatives by the coroot property of a chosen lift of $a$. It preserves
integrality at $x$ by crystallographic integrality. This proves the coroot
property for every level $n$.

Every affine root is such a form or its negative with $a$ positive. The
bounds on $a(d)$ then show that $p=x+d$ is regular, and the signs of all
roots nonzero at $x$ agree at $x$ and $p$. Hence $x$ belongs to the chamber
closure. For the gallery based at $p$, `cross_repr` represents every separating
reflection by a positive derivative and a level, and `cross_iff` detects
separation by a strict sign change in that coordinate.
