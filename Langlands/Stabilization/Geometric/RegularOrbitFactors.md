# Place projections of a regular stable orbital class

Arthur, *A stable trace formula I*, §1, (1.6), sums ordinary orbital
integrals in a stable class. To compare such sums with the products
in *A stable trace formula III*, §3, pp. 39–41, one needs to count
ordinary classes when passing to local arguments. This module gives
the indexing bijection, without measure factors.

Fix a regular stable class $\delta$ for the central character and let
$V$ contain all archimedean places. At each $w$ take the finite set
$S_w$ of **distinct** projections of the ordinary classes of $\delta$.
`projection_eq` identifies each projection with the orbit under local
conjugation and central translation. Thus projections at the same place
that meet are equal. `factorEquiv` gives a bijection
$$
 \delta.\mathrm{orbits}\ \simeq\
 \left\{(p_w)\in\prod_w S_w\;\middle|\;
   \text{some point of the central height domain has coordinates in all } p_w
 \right\}.
$$

For the forward direction, an ordinary orbit is determined by its
projections. In `mem_iff` take the $w$-coordinate of each chosen
conjugator and central multiplier and combine them into two tuples.
Central correction allows unrestricted conjugators, so the resulting
point belongs to the original orbit. Conversely, a local conjugator
and multiplier can be extended by the identity away from their place.
This proves the description of each projection. Every lift in an
ordinary class is in the domain by central height compatibility and
closure under conjugation by domain elements.

For the reverse direction, a point witnessing admissibility has both
strong regularity and trivial geometric central stabilizer at each
place, inherited from the corresponding projection. It consequently
determines an orbital class. Comparing each coordinate to one fixed
member of $\delta$ gives stable relatedness modulo the torus. Completeness
of the regular stable class then puts the new class in $\delta$.
The intersection property for projections recovers exactly the specified
tuple. The height condition is retained in the bijection.
