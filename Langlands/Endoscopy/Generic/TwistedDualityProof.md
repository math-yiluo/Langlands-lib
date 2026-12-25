# Duality on the moving and fixed summands

`twistedDuality` proves `TwistedDualityStatement`. Apply `adaptedLattice`
separately to the moving space with projection onto its first coordinate
and to the fixed space with projection `q`. The moving polarization identity
is exactly the required identity once the complementary projection is
written as projection onto the second coordinate. Write `L` and `Z` for
the resulting compact open subgroups.

At scale one, stability of `L` under the first projection also gives
stability under the second by subtraction. On each moving axis take the
preimage of `L` under twice the inclusion. This is open by continuity and
compact because it equals the image of `L` under half the projection.
The two preimages `A` and `B` therefore give the exact equality
`D ((A × B) × Z) = L × Z`, where `D` doubles only the moving coordinates.
Scaling gives the required product decomposition at every level. Both
projection properties and the fixed summand's annihilator and phase tests
now follow from the two applications of `adaptedLattice`.

For the ambient phase, write a test vector as `t` times an element of
`L × Z`. The two signs in the inverse phase cancel. The splitting identity
for the bracket, additivity of the character and symmetry of the forms
turn the test into a product of two pairing characters with arguments
`t⁻¹ • d m` and `t⁻¹ • d' v`. Testing the two coordinate axes separately
shows that this product is identically one exactly when each argument
belongs to the respective annihilator. The two scaled duality equivalences
identify these conditions with membership in the sums of the scaled
subgroups and the respective kernels. Combining the two decompositions
coordinatewise gives the ambient sum, as required.
