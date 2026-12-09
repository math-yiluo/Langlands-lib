# The real-place Kazhdan–Patterson Mellin kernel

For an upper root at a real infinite place, let \(H(\theta)\) be the positive
coroot at \(1/\sin\theta\) from the lifted real Iwasawa identity. Assume the
inducing character of the untwisted section takes this positive coroot at
radius \(a\) to \(a^\beta\). The flat parameter and the Borel half-modulus change
the power to `kpPlaceCorootExponent`. Consequently the weight at angle
\(\theta\) is \((\sin\theta)^{u+1}\), with \(u\) equal to minus that exponent
minus one.

The canonical upper-root lift is realized in the lifted radical of a maximal
block parabolic, so the induced section is invariant under it on the left.
The lift \(L(\theta)\) of the signed rotation projects into the standard compact
subgroup. For a point \(g\) over that subgroup, the remaining flat section value
is the untwisted value \(\varphi(L(\theta)g)\). These identities give
`exists_kpRealRankOneCotangentAmplitude`.

The chart pullback gives a smooth amplitude. The cotangent substitution contributes
\((\sin\theta)^{-2}\) in absolute value, and `angleNumerator` continues the
resulting weighted angle integral after clearing its possible poles.
`exists_kpRealRankOneNumerators` gives holomorphy on the preimage of
\(\operatorname{Re}(u)>-(N+1)\), and integrability and agreement with the cleared
root integral for \(\operatorname{Re}(u)>0\).
