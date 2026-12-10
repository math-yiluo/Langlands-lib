# Holomorphic reciprocal-gamma normalization of the complex intertwiner

`KPComplexIntertwiningNormalizationStatement` gives a holomorphic value for the
reciprocal-gamma multiple of the complex intertwining integral for every Weyl
permutation and every evaluation point. It agrees with the integral on the
region of convergence. The input is a smooth flat principal-series family,
with its restriction to the unitary subgroup fixed throughout the family.

The proof uses Iwasawa decomposition at the evaluation point. The unitary
factor gives a right translation of the family. To obtain an ambient smooth
profile, the proof extends the section at parameter zero from the compact
unitary matrices. The local extensions come from the smooth extension to the
open set of invertible matrices in `PrincipalSeriesStability`. The holomorphic
jet theorem is applied to this profile with a one-point auxiliary space, and
point evaluation gives the value at the identity for the translated family.
On the convergence region, right translation and principal-series covariance
recover the original evaluation point. Its diagonal character is an entire
function of the inducing parameters because its powers have fixed nonzero
bases.

The normalization uses the complex intertwining integrals and reciprocal
factors of Kazhdan–Patterson, *Metaplectic forms* (1984), §I.6.
