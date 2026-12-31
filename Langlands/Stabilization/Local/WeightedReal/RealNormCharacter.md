# Smooth real multipliers compatible with norm charts

This is a step toward the character argument in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, V.2.1 (6)–(8),
printed pp. 496–497. Use a rational origin to write a normalized affine
character as a homomorphism $\chi:G(\mathbb R)\to\mathbb C^\times$.
`IsGeometricMultiplier` requires triviality on the real points of the
derived group and a continuous extension to the geometric points that is
invariant under geometric twisted conjugation. Here the algebraic closure
of $\mathbb R$ carries the topology transported by an $\mathbb R$-algebra
isomorphism with $\mathbb C$, chosen together with the extension.

`RealNormCharacterStatement` makes four assertions for affine groups of
locally finite type over $\mathbb R$ with twist $\alpha$.

* Such characters are smooth for any given finite-dimensional real Lie
  group structure with the specified point topology. They are invariant
  under rational twisted conjugation and constant on geometric twisted
  conjugacy classes of real points.
* For connected reductive $G$ and geometrically inner $\alpha$, two real
  points lie in the same left coset of the real derived group if and only
  if all these characters take equal values on them.
* For every `NormData` chart to a target $H$ with twist $\theta$ and every
  such source character, there is a geometric multiplier $\psi$ on the
  target and one $c\in\mathbb C^\times$ such that
  $\chi(p)=\psi(\delta)c$ on every related real pair $(\delta,p)$.
* Pullback through an `Auxiliary` projection gives a geometric multiplier
  upstairs and is trivial on the auxiliary central torus.

The constructions behind these assertions are restriction from the
complex points, separation by the characters of the complexified cocentre,
and the comparison of `NormCharacterStatement`. Continuity of the target
character follows by the open mapping theorem applied to the surjection
from the source torus to the target cocentre on complex points. Pullback
uses equivariance of the auxiliary projection. These assertions concern
a separating family and the norm relation. They do not assert covariance
of transfer on distributions or classify all affine characters.
