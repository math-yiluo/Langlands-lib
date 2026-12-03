# The unramified determinant weight for cyclic induction

For an unramified extension of finite `p`-adic fields `E/F`, let `κ` be a
circle-valued character of `Fˣ` with kernel the image of the norm from `Eˣ`.
The normalized order on `Fˣ` gives the character as
`κ(a) = κ(ϖ_F) ^ ord_F(a)`. The uniformizer value has order `[E : F]`, and
`κ` is continuous. Its determinant pullback is trivial on the integral
compact subgroup used to normalize the spherical Haar measure.
`cyclicInductionCharacter` proves these assertions in
`CyclicInductionCharacterStatement` at independent field universes.

`kappa_eq_one_iff_dvd_order` applies `unramifiedNormMembership`. Dividing a
field element by the uniformizer to its order gives a unit of order zero.
Testing powers of the uniformizer turns membership in the kernel into
divisibility by `[E : F]`, which gives its exact order. The kernel contains
the open subgroup of elements of order zero, so the character is constant
on a neighborhood of the identity. An integral invertible matrix has
determinant of normalized absolute value one, and hence determinant order
zero.

For `inductionTransferFactorTwo_eq_uniformizer_zpow`, suppose the product
of the resultant `cyclicResultantProduct σ d γ` with the unit `e` is the
image of some `a : Fˣ`. In an unramified extension the normalized orders
of `a` and its image agree by
`ramificationIndex_mul_ord_relative_algebraMap`. The normalized absolute
value one of `e` gives order zero, so the second transfer factor is the
uniformizer value raised to the order in `E` of the resultant product.

The character and its determinant pullback are those used by Waldspurger,
*Sur les intégrales orbitales tordues pour les groupes linéaires* (1991),
II.1–II.2, pp. 856–857. The transfer factor computation uses the unit
normalization of Henniart–Herb, *Automorphic induction for GL(n)* (1995),
§3.3, p. 140, and §7.8, pp. 169–170.
