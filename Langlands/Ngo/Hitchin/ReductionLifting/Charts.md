# Étale charts over a square-zero thickening

`Param.lift` applies the affine square-zero lifting theorem for a smooth morphism to the affine presentation of the test scheme, then transports the resulting lift across its canonical isomorphism. The projection and reduction are both specified.

`Param.cover` starts with a smooth surjection on the closed fibre. On the spectrum of a ring $A$ with square-zero ideal $I$, every point comes from $\operatorname{Spec}(A/I)$. Take an étale local section of the smooth surjection and a standard étale chart through a point lying over the chosen one. Lift the standard étale algebra using `StandardEtaleLift.exists_etale_quotient_lift`. The quotient ring equivalence identifies the chart modulo the extended ideal with the original chart, so the resulting square is cartesian by the pushout description of the quotient.

For an arbitrary quasi-compact base, do this on affine opens, using the ideal extended from the parameter scheme. Take a finite subcover by the open images of the resulting étale charts. The finite disjoint union is affine and étale over the base. Universality of finite coproducts gives its reduction as the disjoint union of the reduced charts, with the sections combined by the coproduct property.
