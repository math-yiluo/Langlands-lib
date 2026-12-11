# Convergence of partial archimedean inversion integrals

The partial inversion integral uses the coordinates and measures of a
selected subset of the infinite places. The argument multiplies the local
inverse Weyl arguments at those places. Each such argument uses the
canonical lift of the local upper unipotent, and the partial product has
trivial finite projection.

`KPPartialArchimedeanWeightIntegrableStatement` gives integrability of the
spherical weight of this argument, followed by any fixed purely archimedean
right multiplier. The input exponents are strictly decreasing. The adelic
weight factors into local spherical weights. The omitted-place weights
depend only on the fixed multiplier, and the selected weights are
integrable by the local positive intertwining convergence criterion.

`integrable_kpPartialArchimedeanInversionIntegrand` then proves absolute
convergence for a continuous function bounded by the spherical weight.
The continuous lifted argument gives measurability, and the partial weight
gives an integrable majorant.
