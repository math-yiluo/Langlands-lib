# Naturality of the norm equations and their split coordinates

This is the change of coefficients needed for the split kernel calculation
in Mœglin–Waldspurger, volume I, III.2.2 (2)–(3), pp. 323–324. The
formulation follows the explicit tensor equations of `NormBaseChange`
and the chart of `NormCoordinates`.

Over a characteristic zero field $K$, fix the family of finite extensions
$E_{jm}\subset\overline K$, with finite block set $J$, finite coordinate
set $I$ and rows $m:I\to\mathbb Z/N$ for a natural number $N$. Let
$f:R\to R'$ be a $K$-algebra map. Take a homomorphism $b:T\to T'$ of
abelian groups and maps $i:T\to(R^\times)^I$, $i':T'\to(R'^\times)^I$
such that $i'b=f^\times i$ coordinatewise.

`NormNaturalityStatement` asserts existence and uniqueness of a group
homomorphism on the solution groups with the following formulas and
compatibility. The base variable maps by $b$, each block variable by
$f^\times$, and each tensor unit by the map induced by $1\otimes f$.
Whenever the coefficient rings have compatible $\overline K$-algebra
structures and $f$ respects them, the split chart carries this map to
$b$ on the base and $f^\times$ on every free coordinate. This holds
for every choice of distinguished block, with the inclusions of the
intermediate fields used as distinguished embeddings.

The calculation concerns coefficient maps. It does not require the
existence of a distinguished block for the first three formulas or
assert descent to a smaller field.
