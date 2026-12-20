# Ordinary spectral hypotheses for radial powers at infinity

`KPArchRadial.radialPowers` proves `RadialPowersStatement`. Work over a totally complex number field with compact additive adelic quotient. Fix a positive rank $r+1$, a nonzero natural degree $n$ and a Borel Haar measure on $\mathrm{GL}_{r+1}(\mathbb C)$. There is a positive scale $a$, independent of the radii and the ordinary summand $S$, with the following property.

Suppose the smooth compact kernels $g_j$ at infinity are pointwise the ordinary tensors `archLinearPower` of the matched radial convolution powers at the chosen radii. If the initial operator at $g_0$ on $S$ is nonzero, then `KPTraceLinearPowers S g a` holds. For $T$ the operator at $g_1$ and $\pi$ the infinite representation of $S$, the product $T\pi(x)T\pi(y)T$ is symmetric in $x,y$. These are the two ordinary hypotheses of `kpTraceSimplePowers`.

## Proof

Compose the factorization of the infinite adelic group with the matrix model at each complex place. In these coordinates `BiUnitary.powers` gives left and right unitary invariance factor by factor, hence for the tensor. The scale comes from `archLinearPower_scaled`. This also gives scalar integrability at each index. The unitary action has continuous orbit maps and preserves norms, so the weighted orbit maps are Bochner integrable. The ordinary infinite Haar measure is inversion invariant by `kpTraceLinearHaar_inv`. Apply `unitaryGelfand` to the integrated operator at index one.
