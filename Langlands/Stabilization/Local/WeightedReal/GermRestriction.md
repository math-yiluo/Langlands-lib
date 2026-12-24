# Restricting logarithmic representatives to the ambient regular locus

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.6.1, pp. 564–565, note invariance under translation by
\(\mathfrak a_G\). V.6.2, pp. 565–566, uses this description for smaller
Levis in the uniqueness proof. `GermRestrictionStatement` gives the
translation and restriction facts and isolates the estimate that allows
one to change a tensor lift in that argument.

Let `R` be the ambient root system, \(a=\mathfrak a_M\) a Levi split
space, and `T` a root subsystem for which \(a\) is also a Levi split
space. The application takes `T` to be the roots of an intermediate Levi.
Translation in \(a\) by a vector in `centralSpace R` preserves regularity
and the value of every logarithmic function. This also applies with `T`
in place of `R`, allowing the smaller-Levi functions to be evaluated
modulo the corresponding central space.

Every nonzero projected form for `T` is among those for `R`.
`restrictRegular` therefore includes the ambient regular locus into the
one for `T`. `RestrictionLaws` states that the inclusion preserves approach
to zero through the adequate domains, with the same angular constant.
Pullback takes logarithmic representatives to logarithmic representatives
and weakly zero functions to weakly zero functions. Weak decay always
uses one positive exponent valid for all angular constants.

Finally let \(z,z'\) represent the same tensor of logarithmic germs for
`T` with coefficients in a complex vector space \(D\). Suppose a family
of linear functionals \(A_H\) on \(D\) has, for each fixed \(d\), a
logarithmic representative for \(H\mapsto A_H(d)\) up to weak equivalence
on the ambient regular set. Then
\[
 H\longmapsto A_H(z(H))\quad\text{and}\quad H\longmapsto A_H(z'(H))
\]
are weakly equivalent there. In the uniqueness argument on p. 566 the
needed scalar expansion comes from V.2.4(5), p. 505. The assertion here
is the implication from the expansion to independence of the lift.
No norm or uniformity in \(d\) is required.
