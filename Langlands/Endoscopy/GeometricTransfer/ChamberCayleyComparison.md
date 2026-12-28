# Comparing the two sides by regular orbital integrals

`Cayley.Wall.Comparison` gives a sufficient local criterion for the
comparison of chamber derivatives used in Mœglin–Waldspurger, vol. 1,
I.5.2, proof of (3), pp. 122–123. It applies to the ordinary connected real
group of the invariant integral jump theorem.

Fix a family $B$ of elliptic pieces, a test class $x$, a direction $v$ on
the wall, and functions $f,g$ in the chamber coordinates. A comparison uses
one Schwartz function $\varphi$ and a wall `L` whose transformed lift runs
along an exponential ray. Its two identities concern regular points only.
For every sufficiently small positive $t$, the neighborhoods in these
identities may depend on $t$.

* In exponential coordinates $Z$ at $s(t)$, the invariant integral of
  $\varphi$ is $a f(tv+MZ)$ on the positive side of the normal coordinate
  and $a g(tv+MZ)$ otherwise. The linear map $M$ is onto and $a\ne0$.
* At the transformed point $z(t)$, on a positive half-space in exponential
  coordinates $Z'$, the integral equals $b$ times the extension of $x$ in
  an outside chart at $q(t)+NZ'$. Here $\|q(t)\|\le t$ and the half-space
  contains the positive split direction.

## Consequence for derivatives

`Comparison.words` assumes $f,g$ smooth at zero. For any order and fixed
tuple of directions the difference of the corresponding derivatives at
$tv$ is a `Word` in the outside derivatives, allowing polynomial poles.

To prove this, equip $\varphi$ with the smooth transformed extension given
by `exists_test`. The signed denominator theorem makes both punctured
normal half-lines regular near the original wall point (`regular_normal`).
Openness of regularity and persistence of the sign upgrade the first
identity to agreement on neighborhoods of those normal points
(`Comparison.faces`). On the transformed side, `regular_split` gives
regular points on the positive split ray approaching the wall. Again the
second identity holds on neighborhoods, where the smooth extension agrees
with the invariant integral. This is precisely the closure property
`Comparison.patch`. The theorem `transformed` now reads all transformed
derivatives from the outside chart. `OnRay.word` converts them to words
for the jumps of the original derivatives. `Faces.words` lifts the chosen
directions through $M$ and removes the common factor $a$.
