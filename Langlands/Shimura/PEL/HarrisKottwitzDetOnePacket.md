# The determinant-one packet tests and restriction on classes

The determinant-one packet fibre consists of actual Hilbert realizations
with four tests. The action is unitary, its compact-finite matrix
coefficients are square-integrable, the scalar roots of unity act
with the prescribed values, and the Lie action has the prescribed
common infinitesimal character on the traceless product.
`HarrisDetOnePacketClasses` takes bounded Hilbert equivalence classes
of these realizations.

The map `harrisNormOnePacketToDetOne` restricts norm-one packet members
to that fibre. The scalar character is the product of the powers
given by the sums of the dual weights. On a scalar root, the
determinant-one inclusion equals the scalar-circle inclusion, giving
the root test. The restricted Lie action has the required character
by the traceless comparison and conjugation on the common finite-vector
space.

To compare square-integrability, use the probability Haar measure on
the scalar-circle product and push forward its product with Haar measure
on the determinant-one group. The result is Haar measure on the matrix
group, so invariance under Haar rescaling allows the prescribed
norm-one Haar measure transported by the matrix chart. The scalar
character has unit norm, so the matrix coefficient test agrees with
the determinant-one test. In positive dimension `0 < n`, for a jointly
continuous action of `HarrisUnitaryGroup n I d` on which the scalar
circles act by the power character, any Haar measure on that group and
any s-finite Haar measure on the determinant-one product, this
equivalence of square-integrability is
`memLp_harrisDetOneProductRestrict_iff_haar`. At this fixed character, every bounded
intertwiner of the restricted actions intertwines the original
actions, proving injectivity on classes.
