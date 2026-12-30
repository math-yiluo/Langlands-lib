# Ordinary Haar measure of the finite integral box

For an archimedean set $W$ in the matrix group of rank $r+1$, `kpTraceLinearBox W` requires archimedean component in $W$ and membership in the integral subgroup at every finite place. The same definition works in arbitrary rank. The box gives a way to compare Haar normalizations in the restricted trace and in local coordinates.

Assume a number field $K$ with compact additive adele quotient and a cuspidal index `S : KPLinearIndex K r`. Let $m$ be `ArchimedeanGL.leftHaarMeasure` and $c$ the positive real chosen by `kpLinearFactors_commonScale K r`. If $W$ is measurable and $0<m(W)<\infty$, `KPTraceLinearBoxStatement` says that the preimage of the box under `adelicHomeomorph` is measurable and has Haar measure $c\,m(W)$ on the adelic group of points.

## Proof

`kpTraceLinearBoxVolume` rewrites the finite conditions using `kpTraceCompletion.finite` and `kpTraceCompletion.integral`. The resulting intersection is closed since each integral open subgroup is closed. The infinite condition is measurable, and its measure in the archimedean chart equals $m(W)$ by measure preservation. Apply the box identity of `exactFactors S`, the factorization underlying `kpLinearFactors S`. Every finite integral subgroup has volume one and the factorization constant equals $c$ by the common scale identity.

At a single finite place `kpTraceCompletion.integral_volume` pushes the volume-one measure through the same completion chart. For any other local Haar measure $\nu$, `kpTraceCompletion.integral_scale` multiplies the real volume of the integral subgroup under $\nu$ by the Haar scalar converting $\nu$ to the chart measure. The product is one by uniqueness up to scaling.
