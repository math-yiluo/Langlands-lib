# The quadratic real inverse on an adelic rotation slice

Let \(g\) have orthogonal component at the real place. The height character
of \(k(t)g\) then equals that of \(g\).
`kpRealRotationFlatFamily` divides the flat family by this base-point
height character, so its value on \(k(t)g\) is the original section value
for every flat parameter. This uses
`iwasawaNorm_inclusion_mul_of_mem_unitaryCompact`.

`kpRealQuadraticFlatSliceInverse` considers the two signed representatives
\(k(\pi/2)\) and \(k(-\pi/2)\) on that slice. The two inputs are smooth
genuine sections with the indicated flat Borel transformation laws.
For each section the chosen parameter curve realizes its real root
exponent \(u=d.\mathrm{exponent}/2+\nu_i-\nu_j\).
Each local continuation satisfies the cleared cotangent equation and
the holomorphy condition in `IsKPRealRotationLocalNormalization`.

The proof uses the induced transformation law for invariance under the
upper root and `kpRealAngleCovariance` for the positive coroot. The
negative quarter-turn chart is `kpRealOppositeAngleChart`. Smoothness of
the sections gives \(C^1\) rotation amplitudes, and genuineness makes
them antiperiodic under a full turn acting by \(-1\).
`IsKPRealRotationLocalNormalization.eq_angle` identifies the two
continuations with the shifts \(0\) and \(-\pi\) of the real angle
transform. When the first continuation at \(u\) gives the second
section along the rotation slice, the opposite transform at \(-u\)
has value \(2f(g)\) at the base point in
\(-1/2<\operatorname{Re}u<1/2\).
