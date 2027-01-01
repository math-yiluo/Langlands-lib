# The support size and degree of an actual inertial class

Fix the actual `BernsteinStandardFamily` of a connected reductive group over
a nonarchimedean local field, including a maximal split torus $T$ and a
generic cocharacter. We use the affine rational point topology, assuming
an affine structure map locally of finite type and the locally compact and
nonarchimedean group properties of the rational points.

## From inertial support to rank

In `Langlands.Aubert.General.RationalPointFamily`,
`rationalBernsteinComponentSize` sends the class of a standard cuspidal
pair $(M_I,\rho)$ to $|I|$, the number of retained simple roots. To descend
this function along the quotient, observe that inertia-related pairs have
isomorphic Levi schemes. Restriction of characters in the two directions
induces inverse additive maps. Extending scalars from the integers to the
rationals shows equality of rational character ranks. By
`rationalBernsteinDegree_eq_levi` this gives equality of the two numbers
$\operatorname{rank}(T)-|I|$. The relative rank formula and simple-root
basis bound both cardinalities by the split rank, so natural subtraction
can be cancelled.

`rationalBernsteinComponentDegree` computes the degree at this size as the
rational character rank of the Levi of any representative.
`rationalAubertRank_of_bernsteinBlock` proves that membership in the actual
Bernstein block implies `rationalAubertRank` at that size, even without a
finite-length hypothesis. It uses the equivalent saturated block property
at the common carrier universe. An irreducible subquotient then comes with
an actual inducing datum in the specified class. Pullback to the literal
Levi subgroup preserves irreducibility, while cuspidality and occurrence
as a subquotient are already part of the support presentation. This gives
the required `rationalAubertSeries` witness.

## Origin

This links the inertial quotient of `CuspidalSupport.BernsteinData` and
`CuspidalSupport.BernsteinBlock` to the size indexing of `RationalAubertRank`.
The quotient follows Renard, *Représentations des groupes réductifs p-adiques*,
9 July 2026 version, VI.7.1, printed pp. 180–181
(`renard-2026-representations-groupes-reductifs-padiques`). The size convention
is Cheng and Kaletha (`cheng-kaletha-2607-10660-v1`), Definition 2.4.1,
p. 10, with the degree used in Theorem 2.5.1, p. 12. The result here is
a rank computation and a support inclusion. It does not assert Ext vanishing
or compute the Krull dimension of a coordinate ring.
