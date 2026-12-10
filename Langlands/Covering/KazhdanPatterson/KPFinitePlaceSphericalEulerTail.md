# The finite spherical Euler product for the intertwining integral

This module derives the partial Hecke quotients from the local spherical
calculation in Kazhdan and Patterson, *Metaplectic forms* (1984),
Proposition I.2.4, and the global product formula of Proposition II.1.2.
The product outside the selected places omits their local factors from
the full Hecke \(L\)-functions in the normalization on pp. 110–111.

`KPFinitePlaceSphericalEulerIntegralOfVectorStatement` applies the
finite-place spherical integral formula to a normalized spherical factor
of an adelic section. The star character restricts to the inducing
central character, which acts by the given faithful character on the
coefficients. The local star subgroup contains the lifted integral torus,
and the star character is trivial on its intersection with the lifted
level. The Weyl lift and evaluation point lie in the lifted level. With
the normalized splitting, the local Haar measure giving the ring of
integers volume one, and the positive twisted inversion-root
inequalities, the local factor is integrable and its integral is the
product of finite spherical root factors. The proof transports the star
character and spherical vector to the local principal series and applies
`kpFinitePlaceSphericalEulerIntegral`.

`KPFinitePlaceSphericalEulerTailStatement` treats ranks at least two.
For each Weyl element it chooses a real bound on the real parts of the
scaled twist differences along its inverted roots, independent of the
finite set of selected places. Above that bound, the untwisted exponent
and twist satisfy the local inequalities and the partial Hecke quotients
converge. For a factored section with normalized spherical factors and
the required star data and integral lifts outside the selected places,
the complementary local integrals have product equal to the product of
partial Hecke quotients there. This product is nonzero. The proof uses the
normalized tame splitting, projects the Weyl lift onto the local
permutation matrix, and multiplies the convergent products from
`exists_hasProd_kpNumberFieldSphericalRootFactors` over the inversion set.
The empty inversion set gives the constant product one.
