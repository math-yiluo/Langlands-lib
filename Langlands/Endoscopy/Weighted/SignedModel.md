# A common model from signed root coordinates and simple reflections

This module derives a generator criterion for the common complexes used
in comparing the torus term of Mœglin–Waldspurger I.6.3(13).

`WeylCup.SignedAction` takes a reference action preserving positive roots
and a Coxeter group acting through the same group of symmetries. Every
symmetry must factor as a Weyl element times a reference element. The
reference action permutes the simple reflections compatibly with the
specified action on the Coxeter group. By Coxeter induction the reference
elements and simple reflections generate the symmetry group as a monoid.

`SignedAction.Input` supplies a regular cochain and a point in the original
torus complex. For multiplication on the right by a generator, require
the ordinary rule on the reference subgroup and the cancelled inversion
product of `SignedDefect` on each simple reflection. The point equation
is also required only at these generators. Indeed, with point $v$ write
$f(k)=v^{-1}k(v)$. The elements $k$ satisfying
$$
d(x(gk))=d(x(g))\,g(f(k))
$$
for every $g$ form a submonoid by the cocycle law for $f$. They contain
the generators because $d$ kills every coroot. Taking $g=1$ gives the
point equation since the base multiplication rule forces $x(1)=1$.
`Input.cycle` then applies `cycle_of_generators` to fill the auxiliary
coordinates with unit auxiliary point.

`SignedModel.model` uses this result on both sides, taking trivial action
on the complex scalars of the dual root coordinates. The logarithmic
pairing and local reflection tests for these filled cycles are inputs.
The construction does not assert these tests for a specific root system.
