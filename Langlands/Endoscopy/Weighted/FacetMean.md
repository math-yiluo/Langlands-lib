# Averaging a test indexed by height and grade action

In Waldspurger, *Endoscopie et changement de caractéristique, intégrales
orbitales pondérées*, §5.3, pp. 1786–1787, the test in the leading term
is a sum over heights and residual group elements. Here the compact has
probability measure and the residual variable is the induced permutation
on the indicated grade. An inclusion of compacts as in `FacetHeightLaw`
allows this grade to come from a larger group.

For a parabolic \(Q=LU\) write \(H_Q(x)\) in the common flat and
\(\rho(x)\) for that permutation. `Inherited.Parabolic.label` is the
pair of these values. The function `mean` is

\[
 \sum_{H,\sigma} p(H,\sigma)\,\psi(H,\sigma)
 =\frac{1}{\operatorname{vol}(K_v)}
   \int_{K_v}\psi(H_Q(x),\rho(x))\,dx ,
\]

where \(p\) is `outerMass`. The equality `integral_mean` permits any
extension of the integrand to the group and values in a complete real
normed space. One may apply it separately at every argument of a grade
test.

`integral_labels` proves the formula for any locally constant labeling of
a compact open subgroup. Compactness makes its range finite. Its fibers
are open in the subgroup and thus open in the group. The proof writes
the extended integrand times the indicator of the subgroup as a finite
sum of functions constant on the individual fibers and zero elsewhere.
The integral of each is the fiber volume times that constant. The terms
outside the finite range vanish.

For the application, local constancy of both components gives local
constancy of the pair. `outerMass_eq` identifies the fiber probability
using the bijective evaluation on rational characters. `mean_const`
then uses positivity and finiteness of the volume to recover a constant
test. `mean_eq` compares the sums term by term under equality of their
joint probabilities.
