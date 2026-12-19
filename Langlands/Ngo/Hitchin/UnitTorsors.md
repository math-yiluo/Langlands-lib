# Restriction of multiplicative torsors

Let $p:X\to Y$ be finite flat and locally of finite presentation, and let a
smooth affine commutative group $J$ over $Y$ represent the restriction of
units via `E : UnitRestriction p J`. The proposition `UnitTorsorStatement`
asserts the existence of a `UnitTorsorEquivalence E`. Its functor $F$ from
fppf multiplicative torsors on $X$ to fppf $J$-torsors on $Y$ is an
equivalence equipped with bijections
$$
F(P)(T)\simeq P(T\times_Y X).
$$
These bijections are natural in both the test scheme $T$ and the torsor
$P$, and equivariant for the isomorphisms `E.gmPoints T`. This module
states the existence theorem without proving it.

Given the comparison, `UnitTorsorEquivalence.product` constructs a
contracted product of $F(P)$ and $F(Q)$ with result $F(R)$ whenever $R$ is
a specified contracted product of $P$ and $Q$. The argument needs only the
pointwise data of the comparison. On the product of the restrictions take
the two projections, evaluate them on the cover, and apply the original
quotient map. Naturality gives the formula `points_productMap` for this
construction on any test and equivariance gives the two scalar laws.
For fixed first point the induced operation on the second factor is a
bijection by `IsTwist.pointEquiv` for the inverse action. Consequently
the map retaining the first projection together with the new quotient
map induces bijections on all tests, so is an isomorphism by Yoneda.

The source of the comparison is the description of the symmetry groupoid
and its tensor operation for a spectral curve in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §4.4.1 (p. 59) and §5.1 (p. 90). In the frame
description of an invertible sheaf, sections of its frame torsor on the
pulled back curve are acted on by precisely the units represented by $J$.
The statement separates the restriction of torsors from both the frame
equivalence and the identification of the matrix centralizer.
