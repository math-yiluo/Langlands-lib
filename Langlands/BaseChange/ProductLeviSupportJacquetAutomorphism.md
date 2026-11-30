# Entrywise covariance on the product-Levi Jacquet support grades

The product-Levi geometric lemma takes the quotient tail of the ambient
parabolic Jacquet support filtration. At the cut given by the complement
of the coarse parabolic locus, `productLeviSupportCut_ker` identifies the
cut with the kernel of the quotient onto the inner Jacquet module.
`productLeviJacquetSupportClass` is the image of the ambient support class
under the resulting graded isomorphism. These classes exhaust the inner
grade. The representative of one such class in the upper inner support step
is the Jacquet class of the section restricted to the coarse Levi, by
`productLeviQuotientMap_mk`.

The comparison to a normalized geometric-lemma piece composes the inverse
of the tail isomorphism with `parabolicJacquetSupportComparison_periodic`.
On each representative the two tail maps cancel, so the pointwise covariance
formula follows from its ambient counterpart. This transfers the fixed-cell
comparison in Bernstein and Zelevinsky (1977), §5 (Theorem 5.2, printed
p. 460, and its proof), to the product-Levi
setting used in Rogawski (1988), Lemma 8.2.
