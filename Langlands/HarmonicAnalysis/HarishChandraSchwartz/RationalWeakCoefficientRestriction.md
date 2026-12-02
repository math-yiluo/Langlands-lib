# The weak projection under restriction of central characters

Suppose that an abelian group `A` acts through the centre of a group `M`
on an admissible representation, and that `B → A` detects unitarity of
every generalized `A`-character. Every generalized weight space for the
original action lies in the weight space of its restricted character.
The images of the unitary spaces lie in the unitary part for `B`, and
the other spaces lie in its complementary part.

The two complementary projections for `A` sum to the original vector.
Applying the unitary projection for `B` to this sum keeps exactly the
unitary projection for `A`. This proves equality of the projections
on the underlying carrier and equality of their ranges.
`unitaryWeightRestrictionEquiv` expresses the resulting equivalence
of `M`-representations.

For a central point at which the norm-one condition detects unitarity,
apply the comparison to the cyclic action by its integer powers.
An exponent on those powers is unitary exactly when the value at the
point has norm one. The coefficient interpretation of `weakPart` then
gives `weakPart_zpowersHom_eq_of_unitary_detection`.

The argument combines the unitary weight decomposition of Waldspurger
III.3 with the weak coefficient construction of Lemma III.5.1.
[La formule de Plancherel pour les groupes p-adiques](https://doi.org/10.1017/S1474748003000082)
