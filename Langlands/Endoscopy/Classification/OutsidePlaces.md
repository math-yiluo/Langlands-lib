# Common good places on the base field

`OutsidePlacesStatement` starts with fixed `FiniteData` for the global lifts
and a finite level $S_0$ of the base field. There is a finite set $S$ disjoint
from the distinguished and auxiliary places. Every other finite place
outside $S$ lies outside $S_0$ and satisfies `FiniteData.GoodAbove`.
This tests **every** prime of the lifting field above the base place,
including both primes in the split quadratic case.

At each such prime the extension is unramified, the prime avoids the
prescribed lifts, and the central characters and total determinant are
unramified. In the unitary case the ambient, simple and primary embedding
characters are also unramified. The localized GL labels have representatives
with trivial Deligne action and trivial restriction to a common subgroup
mapping onto the integral units under local reciprocity. For the unitary
case this is the specified inertia subgroup. In the ordinary case the
condition only specifies its image and the restriction of the labels.

This is a finite support consequence of the complementary local conditions
in Arthur, Proposition 7.2.1(ii), p. 397 and Mok, Proposition 8.3.1(ii)(b),
pp. 236–237, as encoded in `LateFinite`. It separates the finite places
where further tests may be necessary. Identifying spherical transfer or
evaluating a unit test requires additional results.
