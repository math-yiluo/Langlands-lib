# The Lang map of a regular Levi element on the nilradical

For \(z\) in the Levi subgroup, `ParabolicPair.nilradicalLangMap` is the map
\(F_z(u)=z^{-1}uz u^{-1}\) on \(N\). It intertwines left translation by \(a\)
with the map \(v\mapsto z^{-1}az v a^{-1}\).
`nilradicalLangCoordinates` expresses \(F_z\) in global exponential
coordinates. It is smooth, and its derivative at zero is
`nilradicalLangLinear`, the restriction of \(\operatorname{Ad}(z^{-1})-1\)
to \(\mathfrak n\).

For regular \(z\), the fixed Lie algebra of \(z\) is abelian. A fixed
nilradical vector thus commutes with the defining split element \(H_0\),
which also lies in the fixed Lie algebra. The vector is fixed by
\(\exp H_0\) and belongs to its contracting subspace, so it is zero.
This proves invertibility of the derivative in finite dimension.

The inverse function theorem gives an inverse near the identity. Conjugation
by inverse powers of \(\exp H_0\) contracts \(N\) to the identity and commutes
with \(F_z\). It transports the local bijection to a global bijection.
The twisted translation identity transports the smooth inverse at the
identity to every point. `nilradicalLangHomeomorph` gives the resulting
homeomorphism, and `contDiff_nilradicalLangHomeomorph_symm` proves smoothness
of its inverse in exponential coordinates.
