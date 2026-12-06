# Normalized geometric data for the Harris finite Hecke test

The test in the geometric trace comparison of Kottwitz, *On the λ-adic
representations associated to some simple Shimura varieties*, Invent. Math.
108 (1992), §§4–5, combines a real packet average and a finite Hecke
convolution. The finite Haar measure gives the level volume one.

`heckeGeometricSide` returns the normalized global Haar measure together with
its geometric-side datum. It constructs the measure with
`productHaarMeasure`. Compact support of
the finite convolution follows from `hasCompactSupport_splitLocalTest` and
`hasCompactSupport_heckeConvolution`. The definition applies `packetGeometricSide`
with that support and the certified Haar measure to obtain the rational
orbital representatives and measures, with rational centralizer covolumes
equal to one. In the trace comparison one takes \(h\) to be the finite sum of
double cosets at the given level and \(f\) to be the spherical base change
function \(f_j\).
