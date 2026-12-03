# Concentration of the Fourier transform on the geometric generic fibre

For a finite field \(k\), a prime \(\ell\) invertible in \(k\) and a nontrivial additive
character \(\psi\) with values in \(\overline{\mathbf Q}_{\ell}\), the geometric generic
restriction at \(\infty'\) of the arithmetic Fourier transform of a bounded constructible
complex with perverse Weil realization has cohomology only in degree \(-1\).
This supplies the generic cohomology bound used in the proof of Laumon (1987),
Proposition (2.3.3.1)(ii), p. 161.

`isZero_homology_upperStar_of_isZero_restriction` moves vanishing of the adic cohomology
sheaf through the equivalence with condensed module sheaves. Pullback factors through the
open, and exactness of underived pullback gives commutation with cohomology.
`isZero_homology_genericPullback_of_isCurvePerverse` applies this to the nonempty open
provided by `exists_open_isZero_of_isCurvePerverse` using `closedStalkVanishing`.
Every point of a morphism lying over the generic point of the smooth integral curve maps
into this open.

`isZero_homology_infiniteFourierGenericPullback` applies the result to the arithmetic
Fourier transform using `isCurvePerverse_boundedConstructibleArithmeticFourier` and
`puncturedEndToLine_base`. The latter identifies the image of the geometric generic fibre
of the strict trait at infinity with the generic point of the affine target.
