# Twisted cohomology of the complex principal series

`complexPrincipalSeriesTwistedCohomology` proves
`ComplexPrincipalSeriesTwistedCohomologyStatement`. This is the cochain
calculation underlying the twisted Euler–Poincaré number in Clozel,
“Représentations galoisiennes associées aux représentations automorphes
autoduales de GL(n)”, Proposition 3.5.

The proof identifies the tangent quotient with the complex matrix space and
rewrites degree-\(q\) relative cochains as compact intertwiners out of the
tensor product of its \(q\)-th exterior power with the coefficient dual.
Evaluation at the identity gives compact Frobenius reciprocity. For the
diagonal circle with exponents \(\kappa_i\), the inducing character is the top
circle weight in that tensor product. The circle projects the inducing
functionals to the dual of the top weight space, where the full phase torus
acts by the inducing character.

Write \(r=n(n-1)/2\). The top weight in degree \(q\) takes all \(r\)
positive matrix roots and \(q-r\) diagonal factors, together with the top
line of the coefficient dual. This gives dimension \(\binom{n}{q-r}\) for
\(q\ge r\) and dimension zero for \(q<r\). Differentiating the diagonal
circle identifies its weights with eigenvalues of the diagonal Lie action.
The images of the top vectors are annihilated by the raising operators.
Ordered PBW confines the corresponding weight in the cyclic compact Lie
module to the line of its generating vector. Applied to a pair of images,
this makes their evaluations proportional and gives one sign for the
principal-series involution in all degrees. The coefficient involution
contributes its sign on the dual top line.

The Cartan involution acts by negation on the tangent quotient, contributing
\((-1)^q\) in degree \(q\). The cochain operator commutes with the relative
differential. Its scalars in consecutive degrees differ by a sign and are
nonzero, so the differential is zero. The cochain dimensions therefore
give the asserted cohomology spaces, and the same scalar action descends to
each cohomology quotient.
