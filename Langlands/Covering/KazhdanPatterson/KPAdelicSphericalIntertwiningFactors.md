# Finite Hecke factors of the adelic spherical intertwining integral

`kpFinitePlaceLongSphericalFactor` is the product over positive roots of the
finite Tate quotients `L(χᵥ, 0) / L(χᵥ, 1)` for the norm-twisted power-root
characters. This is the finite-place contribution in Kazhdan and Patterson's
*Metaplectic forms*, Proposition I.2.4 and the power-root convention following
Proposition II.1.2.

The local integral formula assumes a tame place, rank at least two, a local
maximal abelian subgroup containing the lifted integral torus, and a
character trivial on the inserted integral level. The inducing character
agrees with the given adelic twist on the power center and with the faithful
character on the coefficients. The real parts of the twisted inducing
exponents are strictly decreasing. The integral is evaluated at the
identity on the normalized adelic coordinate spherical vector. The
additive Haar measure gives the ring of integers mass one.

The proof restricts the inducing datum to the canonical tame local
principal series and identifies the two spherical vectors using the
scalar normalization. Inserting a local powered coroot at a single
finite place identifies the local root-power character with the transported
finite component of the Hecke character. Twisting the central character
adds the norm power with exponent `n(νᵢ − νⱼ)` at the root `(i, j)`.
The real exponent gives a uniformizer value of absolute value less than
one, so the tame rank-one product formula applies. The inversion set of
the longest permutation is the set of positive roots.
