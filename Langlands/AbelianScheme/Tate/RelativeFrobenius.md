# Relative Frobenius on actual Tate modules

`rationalBaseChange_relativeFrobenius` computes the action of relative
Frobenius on the rational Tate module formed from a selected family of
torsion orders. The Tate base-change identification uses the projection
from the Frobenius pullback to the original abelian scheme. After this
projection, relative Frobenius acts by the absolute Frobenius of the
abelian scheme. Naturality moves absolute Frobenius to the source of each
torsion point, giving precomposition with `frobeniusTestMap`. Equality
of the torsion coordinates gives equality on the integral limit and
extends to the rational Tate module.

`rationalTransport_pointIso` identifies the same kind of precomposition
with finite étale path transport when the test points are isomorphic.
The path acts on the multiplication-kernel sections by precomposition
with the inverse point isomorphism. This identifies the maps coordinate
by coordinate before tensoring with \(\mathbb Q\).

These comparisons express the action on the Tate module that enters the
level relation in Kottwitz, *Points on some Shimura varieties over finite
fields*, J. Amer. Math. Soc. 5 (1992), §16, pp. 429–430.
