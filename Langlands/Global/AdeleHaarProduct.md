# Finite and archimedean factors of adelic coordinate measure

The adele ring of a number field \(K\) is the topological product
\(\mathbb A_{K,\infty}\times\mathbb A_{K,f}\).
`adeleCoordinateSplit` expresses this decomposition as a measurable
equivalence from the Borel space of the adele ring to the product of the
two Borel spaces. Given additive Haar measures \(\mu,\mu_\infty,\mu_f\)
on the three spaces, `exists_map_adeleCoordinateSplit_eq_smul_prod`
identifies the image of \(\mu\) with \(c(\mu_\infty\otimes\mu_f)\) for
a positive finite \(c\). The equivalence is additive and bicontinuous,
so transport preserves the Haar property. The product is also Haar,
and uniqueness supplies the positive nonnegative-real scalar.

For a finite type \(I\) of coordinates, `adeleCoordinatesSplit`
regroups the archimedean and finite components into two families.
The map on product measures follows by applying the scalar comparison
in each coordinate and using Mathlib's
`measurePreserving_arrowProdEquivProdArrow`. The powers in
`map_adeleCoordinatesSplit_eq_smul_prod` follow from testing the scaled
product measure on measurable rectangles.

For \(F\) integrable with respect to \(\mu^{\otimes I}\),
`integral_adeleCoordinatesSplit` applies Fubini after the coordinate
change. With the finite coordinates on the outside, the equality is
\[
\int F(z)\,d\mu^{\otimes I}(z)
 =
c^{|I|}\int_{\mathbb A_{K,f}^{I}}
    \int_{\mathbb A_{K,\infty}^{I}} F\bigl((x_i,y_i)_{i\in I}\bigr)\,
       d\mu_\infty^{\otimes I}(x)\,d\mu_f^{\otimes I}(y).
\]
Transport gives integrability for the scaled product. Positivity and
finiteness of the scalar give integrability for the unscaled product
used by the iterated integral. Taking \(I\) to be the inversion set
of a Weyl permutation gives the measure change for the coordinate
integral in `GenuineBorelConstantTerm`.
