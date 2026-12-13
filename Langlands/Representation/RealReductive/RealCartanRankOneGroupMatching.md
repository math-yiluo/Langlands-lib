# Matching normal derivatives from the group Casimir equation

At a rank-one Cartan wall write $z$ for the central coordinates and $q$ for
the quadratic invariant of the split triple. Let $t=\sqrt{|q|}$.
`HasWeightedCartanRayNumerators` means that for $(z,q)$ near zero with
$q\ne0$, multiplying `weightedSliceValue` by $t$ gives $F(z,t)$ along the
split ray $tH$ for $q>0$ and $N(z,t)$ along the compact ray $t(E-F)$ for
$q<0$. The weight in this definition is the square root of the slice density
for the specified linear chart identification.

`exists_matchingCartanRayDerivatives_of_casimir` assumes a Harish-Chandra class
group, the adjoint splitting at the wall and a conjugation-invariant Casimir
eigendistribution with a smooth class function representative on the regular
locus. There is a chart identification such that for any smooth $F,N$ as
above, the first derivatives in $t$ at zero agree for all $z$ sufficiently
near zero. Existence of smooth ray numerators is a separate hypothesis.

The proof uses `exists_regularExponentialSliceIntegral` with the measure
obtained by mapping the product of central Haar measure and Euclidean volume
through the null coordinate model. `eventually_regular_rankOneExponentialSlice`
allows restriction to a ball where $q\ne0$ implies regularity of the
translated exponential. The restriction preserves the quadratic equation,
and the inclusion of test spaces does not change supports. Thus the regular
integral formula applies to the positive first-root patch away from the
cone. `eventually_rankOneWallDerivative_eq_of_cartanRay` gives the conclusion.
