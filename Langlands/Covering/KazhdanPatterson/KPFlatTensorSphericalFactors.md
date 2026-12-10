# Tame long intertwining factors of a flat pure tensor

The flat twist in Kazhdan and Patterson, *Metaplectic forms*, §I.2, p. 62,
multiplies a section by a character of its Iwasawa diagonal. The local
factor `kpFlatLocalTensorFactor` multiplies one tensor component by the
Iwasawa height on the single-place inclusion. The product of these factors
recovers the flat family by `flatBorelFamily_coverMap_eq_finprod`.

The comparison `kpFlatLocalTensorFactor_spherical_comparison` concerns a
nonzero genuine star-induced pure tensor on the KP cover of \(\mathrm{GL}_r\)
with \(r\ge 2\). It assumes strictly positive real twisted root gaps and level
invariance and normalization outside a finite set. Every finite place outside
that set is tame, and its maximal abelian inducing subgroup contains the
lifted integral diagonal torus.

The flat twist preserves level invariance and multiplies the inducing
character by the torus height. On the power-center subgroup this is the
twist of the original central character. The local tensor factor is one on
the lifted level, so its left torus law forces the twisted character to be
trivial on the lifted integral diagonal torus. Spherical uniqueness
identifies the factor with the normalized local vector.

At each such place \(v\), the theorem uses additive Haar measure \(\mu_v\)
with \(\mu_v(\mathcal O_v)=1\). Proposition I.2.4, pp. 62–63, includes one
factor of \(\mu_v(\mathcal O_v)\) for each positive root in the inversion
set, which consists of all positive roots for the longest permutation.
With this normalization, the integral at the identity is the product
over \(i<j\) of \(L_v(\psi)/L_v(|\cdot|_v\psi)\), where
\(\psi=\chi_{ij,v}|\cdot|_v^{n(\nu_i-\nu_j)}\) is the local twisted
power-root character.
