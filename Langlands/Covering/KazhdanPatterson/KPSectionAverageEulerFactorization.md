# Euler product factorization for the flat section average

Kazhdan and Patterson use a torus average to realize their Eisenstein
sections in a space induced from the factorizable torus, and factor the
standard intertwining integral in this realization. In *Metaplectic
forms* (1984), §II.1, pp. 109–111, the display following Proposition II.1.2
uses the full Hecke \(L\)-functions. Here the selected places contribute a
joint integral, and the spherical factors outside the selected set give the
partial Hecke quotients.

`KPSectionAverageEulerFactorizationStatement` gives the factorization
for an averaged section of the number field cover of rank at least two.
It assumes a compact averaging quotient with an invariant probability
measure and uses the adelic additive Haar measure of covolume one.
The finite set may contain any prescribed places and contains the infinite
places. For dominant twisted exponents sufficiently far to the right in
the inverted root directions, the intertwining integral is the integral
of the selected factor over inversion coordinates integral outside the
finite set, multiplied by the nonzero product of partial Hecke quotients
over the inverted roots.

A continuous character on an adelic subgroup is trivial on its
intersection with the product of the lifted levels away from a finite
set. A small complex neighbourhood of \(1\) bounds the values on the
powers of every element in this intersection and forces each value to
equal \(1\). Together with the finite-level condition of the section and
the restricted product condition on the two lifts, this gives the
places where `kpFactorizableSectionsStatement_holds` supplies normalized
spherical vectors. The complementary Euler product comes from
`kpFinitePlaceSphericalEulerTail`, and the convergence statement
`kpSectionAverageFlatIntertwining` allows `kpIntertwiningTailFactorization`
to combine it with the selected integral.
