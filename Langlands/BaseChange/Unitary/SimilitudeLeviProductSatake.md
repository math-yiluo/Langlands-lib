# Satake transforms of external products on a similitude Levi

`linearBlockSatakeTransform` integrates along the upper unitriangular subgroup and then along the diagonal torus. It uses the character of the diagonal factor and the square root of the modulus of its conjugation on the radical. Both Haar measures give their compact open levels volume one.

The Levi product chart carries the torus and radical measures to product measures. The Borel modulus is the product of the factor moduli, and the character on the product torus is the product of its restrictions. The square root factors because the moduli are nonnegative. The integral of an external product then factors over the leading blocks and the last factor.

`leviSatakeTransform_eq_productMiddle` takes the last factor to be the smaller similitude group with its own normalized Satake transform. `leviSatakeTransform_eq_productMultiplier` takes the last factor to be the multiplier torus. In that case the last radical is the identity subgroup and has total mass one, so only the multiplier torus integral remains.

These derived formulas identify the spherical transforms in the standard Levi descent of Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque 257 (1999), Proposition 3.7.2.
