# Imaginary parameters on a compact Cartan

`RealReductiveGroup.compactCartanHomeomorphCartan` identifies the compact
Cartan subgroup of a connected group with the corresponding Cartan subgroup
in the zero group. The forward map is `compactCartanToCartan`. The inverse
forgets membership in the zero group and uses connectedness to establish
membership in the identity component. The Cartan subgroup in the zero
group is compact by `compactSpace_cartanSubgroup_of_isEllipticCartan`,
hence so is the compact Cartan subgroup.

`RealReductiveGroup.re_eq_zero_of_isAnalyticallyIntegral` applies the
unitarity of continuous complex characters of a compact group at
\(\exp X\). The character has value \(\exp(\nu(X))\), whose absolute value
is \(\exp(\operatorname{Re}\nu(X))\). The result also applies to the integral
shift \(2\rho\). Taking real parts then shows that if \(\lambda-\rho\)
is analytically integral, the Harish-Chandra parameter \(\lambda\) is
imaginary on the compact Cartan.
