# Smoothness of compact section averages

`KPSectionAverageSmoothStatement` concerns the section average on a compact
torus quotient with finite Borel measure. It assumes the source function is
smooth in the archimedean directions and has finite level. It also assumes
the left covariance under the subgroup divided out by the quotient, continuity
of the covariance factor, and commutativity of the averaging subgroup.
Then the averaged function is smooth in the archimedean directions.

At each coset, the integrand is a scalar times a left translate of the source
function. Translating and scaling a smooth slice identifies its enveloping
derivatives with the same integrand formed from the corresponding source
derivatives. Those derivatives are continuous and obey the same left
covariance. The joint continuity of the averaging integrand then applies to
each differentiated family. The compact integral theorem
`archimedeanSmooth_integral` produces the smooth slices of the average.
