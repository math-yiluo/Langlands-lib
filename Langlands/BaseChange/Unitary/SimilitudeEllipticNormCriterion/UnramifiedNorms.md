# Local norms for unramified similitude coordinates

The local field data of `UnramifiedEtaleCoordinates` give a compatible valuation
extension in each component and carry a base uniformizer to an element of order
one. The unramified norm formula therefore multiplies order by the component
degree. For an order-zero scalar, `mem_normSubgroup_iff_of_localUnramified` gives a
preimage in one component. Filling the other coordinates with ones gives an
étale norm preimage by the product formula for the determinant norm.

The conjugation of the base coefficient algebra fixes the scalar field and has
order two, since its fixed algebra has dimension one and the coefficient algebra
has dimension two. The cyclic norm formula identifies the determinant norm with
the product of a coefficient and its conjugate. When the coefficient algebra is
a field, its sole component is unramified quadratic over the image of the scalar
field. The component criterion `exists_mul_conj_eq_iff_even_ord` and the scalar
valuation comparison identify its norm image with the units of even order.

These are local ingredients for the elliptic norm criterion of Labesse,
*Cohomologie, stabilisation et changement de base*, Astérisque 257 (1999),
pp. 61–62.
