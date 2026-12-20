# Splitting a sum of heights

Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, p. 154, Lemma 16.14, formula (16.2.2), splits an
ordinary weighted orbital integral along a partition of the places. The
proof there refers to Arthur's splitting for families. This module gives
the pointwise calculation behind that application, up to integration
and descent to the Levi subgroups.

Let $R$ be the root set, $a$ a Levi space and $z$ the central space of
$R$. A `SplittingFaces` consists of a displacement $\xi\in a\cap z^\perp$
regular for every pair with nonzero coefficient. Such a displacement
exists by `exists_generic_displacement`, starting in any chamber. For
Levi spaces $L_1,L_2\subseteq a$, `pair` uses Arthur's section. When
$d(L_1,L_2)\ne 0$, the points $x_i\in L_i\cap z^\perp$ with
$x_1-x_2=2\xi$ are unique. Regularity gives the two faces $Q_i$ of
roots positive on $x_i$ with Levi spaces exactly $L_i$, as proved in
`faces`. The section depends only on the displacement and the pair.

Suppose $-H$ and $-K$ are positive orthogonal sets. Write $v$ for the
volume of the convex hull of the chamber points projected to
$a\cap z^\perp$. Write $v_{L,Q}$ for the corresponding volume using
only chambers above $Q$ and projecting to $a\cap L^\perp$.
`weight_add` proves, in $\mathbb C$,

$$
v(-(H+K))=\sum_{L_1,L_2} d(L_1,L_2)\,
 v_{L_1,Q_1}(-H)\, v_{L_2,Q_2}(-K).
$$

Adding the nonnegative multiples at each adjacency proves positivity
for the sum. Its exponential family is the product of the two families.
Apply `alternateSplitting_of_offWalls` after representing a functional
by its inner product vector. Take the limit at zero through functionals
off all the ambient walls. This set is dense, and its functionals also
avoid every denominator for a face since the face roots belong to $R$.
Thus `twistedWeightLimit` applies to the ambient family and to all the
face families along the same filter. The ambient limit is the projected
volume by `weightHull`. For each nonzero term the two face limits are
identified by `leviFaceWeight_eq_twistedWeight` and `faces`. A zero
coefficient makes the term identically zero. Uniqueness of limits and
passage through the two finite sums give the formula.
