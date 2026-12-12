# Reciprocal Hecke normalization at a split complex place

`KPComplexPlaceIntertwiningNormalizationStatement` concerns a Weyl intertwining
integral of a smooth, flat adelic Borel family at one complex place. The complex
linear group acts through a continuous homomorphic lift into the cover. For
each input inversion \((i,j)\), with \(i<j\) and \(w(j)<w(i)\), the normalizing
product includes the reciprocal complex L-factor of the root-power Hecke
character at \(n(\nu_i-\nu_j)\). The resulting value is holomorphic where
\(n((\lambda_i+\Re\nu_i)-(\lambda_j+\Re\nu_j))>-1\) for all these inversions.
It agrees with the product times the absolutely convergent integral where all
the shifted real root gaps are positive. Each coordinate uses twice Euclidean
area.

`kpComplexPlaceIntertwiningEntire` assumes compact finiteness of the adelic
section and gives the same agreement on the region of convergence with an
entire function. Flat restriction carries the adelic compact orbit span to
a finite-dimensional space containing the local compact translates. The
proof uses the full angular-weight normalization of the compact-finite
complex intertwiner.

The proof applies `kpComplexPlaceFlatRestriction` at the point obtained by
removing the complex component of the original evaluation point. It then
evaluates the complex intertwiner at that component. The comparison of weights
and exponents in `kpComplexPlaceRootWeights` identifies the individual
reciprocal gamma factors. The parameter uniqueness for inverse complex
characters identifies the polar parameters in any supplied presentation of
the same character. Taking absolute values at the positive complex unit \(2\)
identifies the real gaps. The scalar complex continuation pulls back by the
affine shift of inducing exponents. Multiplication by the entire adelic height
restores the original integral.

This is the complex-place comparison for the intertwining integral of
Kazhdan–Patterson, *Metaplectic forms* (1984), §I.6, with the root-power
characters of §II.1, pp. 109–112.
