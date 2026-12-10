# Reflection of the weighted Iwasawa increment law

For \(z\) in the split Lie algebra and \(k\in K\), `sphericalIncrement` is
\(\psi_z(k)=-A(k\exp(-z))\), where \(A\) is the logarithmic Iwasawa projection.
`sphericalIncrementWeight` is \(w_z(k)=w(k\exp(-z))/\Xi(\exp(-z))\), with
\(w(x)=\exp(\rho(A(x)))\). These functions are continuous in \(k\). The weight
is strictly positive and has integral one against normalized Haar measure.
At \(k=1\) the increment is \(z\).

For an inner-type group, `integral_sphericalIncrement_reflection` shows that
the weighted law of \(-\psi_z\) equals the weighted law of \(\psi_{-z}\)
on continuous nonnegative tests \(F\).
Set \(g=\exp(-z)\). The function
\[
x\longmapsto w(x)w(xg)F(A(xg)-A(x))
\]
transforms by the modular character under left multiplication by \(AN\).
In fact, left multiplication by \(AN\) adds the same split coordinate to
both arguments of the coordinate difference, and the two weights together
give the modular factor. The compact integral formula in
`CompactFactorizationRightTranslation` therefore equates its integrals at
\(k\) and \(kg^{-1}\). At these two arguments the compact factor has
weight one and split coordinate zero, giving the reflected identity before
normalization. Inversion symmetry of \(\Xi\) makes the two normalizing
denominators equal.

The weighted law uses the Iwasawa realization of the spherical integral
in Wallach, *Real Reductive Groups I* (1988), §3.6.1.
