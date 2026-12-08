# Harish-Chandra's spherical function and Cartan length

`RealReductiveGroup.IwasawaCoordinates` specifies a maximal abelian subspace
`𝔞` of `𝔭`, a regular element determining the positive restricted roots, and
a homeomorphism whose forward map is `iwasawaMap`. In these coordinates
`g = exp(H(g)) exp(Y(g)) k(g)`. `IwasawaCoordinates.projection` is `H`, and
`IwasawaCoordinates.rho` is the linear form
`X ↦ tr(ad(X)|𝔫) / 2`, with `𝔫` the sum of the positive restricted root
spaces. Commutation with the adjoint action of the regular element makes
this a well-defined restriction. On each restricted root space the trace
contributes its root times its dimension.

`sphericalXi` is the integral of `exp(ρ(H(k g)))` over the maximal compact
subgroup with Haar mass one. Wallach writes the Iwasawa coordinates in
`NAK` order. Since `A` normalizes `N`, changing the order of those two
factors leaves `H` unchanged. The integrand is continuous on the compact
subgroup, and `sphericalXi_pos` gives strict positivity.

`cartanLength` uses the inverse of `cartanMap` from `cartanDecomposition`.
At an element `k exp X` it is the square root of the trace of left
multiplication by `X† X` in the ambient real algebra, as recorded by
`cartanLength_cartanMap`. The positive involution yields a norm via the
symmetric trace pairing. Conjugation by the maximal compact subgroup
preserves this norm, since `k† = k⁻¹` and trace is invariant under
conjugation.

The spherical integral is Wallach, *Real Reductive Groups I* (1988),
3.6.1(3), p. 92, at parameter zero as in 4.5.3, p. 125. The Iwasawa
and Cartan maps follow 2.1.6–2.1.8, pp. 44–46. The trace norm is a
choice of the invariant norm used to give the weight in the real
Harish-Chandra Schwartz seminorms, as in Knapp, *Representation
Theory of Semisimple Groups* (1986), §XII.4, pp. 447–451.
