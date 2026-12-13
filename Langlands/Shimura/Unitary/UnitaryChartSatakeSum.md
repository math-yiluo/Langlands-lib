# Weighted sums for extensions from multiplier kernels

This is a measure calculation for the product comparison in Clozel §6.1, pp. 282–285. It uses the spherical chart extension and the integral formula for the normalized Satake transform.

For a chart isomorphism onto a normal subgroup, `ChartLift.weightedSum` evaluates a weight on the images of representatives of the finitely many cosets supporting a Hecke function. Suppose the chart level is the inverse image of the ambient level. Normality moves the first level factor of any contributing double coset past the chart point by conjugation. Thus the support of the extension lies in left cosets of the ambient level represented by chart points. Two such cosets coincide only if the corresponding chart cosets agree.

`ChartLift.integral_mul_weight` writes the weighted extension as a finite sum of constant multiples of coset indicators. Right invariance of the weight and the extension identifies each value. The cosets have measure one by left invariance, so no measurability assumption on the weight away from these cosets is needed.

`tensorIdentity_of_weightedSum` chooses finite spherical tensor expansions on the ordinary and extended groups. Product integration against the corresponding Satake weights converts the two sums of transforms to ambient integrals. Applying the coset calculation reduces their equality to equality of two finite weighted chart sums. The companion module `UnitaryExponentWeight` supplies the finite sum identity for weights that factor through the chart exponents and their norm.
