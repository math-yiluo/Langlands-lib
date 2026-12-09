# Splitting the long intertwining integral at a finite place

`kpLocalLongIntertwiningAtOne` evaluates `kpLocalLongIntertwiningIntegral` at the identity.
It integrates a local scalar section along the lifted upper unitriangular subgroup after
multiplication by the inverse of the coordinate lift of the longest permutation. The coordinates
and measure agree with the local Jacquet integral with trivial additive character and identity
evaluation point.

`kpPlaceSetIntertwiningIntegral_insert_eq_mul` splits off the integral of a spherical factor at a
tame finite place when that place is added to the finite set of unrestricted coordinates. The
global section is a pure tensor with local factors equal to one on the lifted levels outside the
finite set, where the levels are tame. The evaluation point is represented by a family in those
lifted levels. The inverse rational Weyl lift has a representative in the lifted level at the
added place. Right translate the section by the evaluation point and specialize the Jacquet
splitting to the trivial additive character. Right invariance under the lifted level at the
added place leaves the local scalar factor unchanged. The adelic measure is additive Haar, and
the local measure gives the integer ring volume one.

`borelIntertwiningIntegral_eq_hasProd_mul_kpPlaceSetIntertwiningIntegral` applies the one-place
formula along the exhaustion by finite place sets. Absolute integrability gives convergence of
the restricted integrals to the full integral. Convergence of the local product identifies the
same limit as that product times the initial restricted integral.

These are the integral comparisons underlying the spherical Euler product in Kazhdan and
Patterson, *Metaplectic forms*, Proposition II.1.2, p. 110.
