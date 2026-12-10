# Global exponential coordinates on the parabolic nilradical

For a parabolic pair \(P\), exponentiation identifies the real vector space
\(\mathfrak n\) with the nilradical subgroup \(N\).
`ParabolicPair.nilradicalExpHomeomorph` gives this identification as a
homeomorphism. Its realization in the ambient algebra is smooth.
`ParabolicPair.contDiff_nilradicalLog_comp` gives the inverse smoothness
property. A map from a real normed vector space into \(N\) has smooth
logarithmic coordinates whenever its realization in the ambient algebra is
smooth.

The proof uses the contracting subgroup for \(q=\exp H_0\).
`nilradical_eq_lieAlgebra_inf_contractionSpace` identifies its Lie submodule
with \(\mathfrak n\), and `toUnits_mem_contractUnits_iff` identifies its points
in the realization with \(N\). The contracting-subgroup exponential
bijection therefore gives the group exponential bijection. Around each
point of \(N\), the local ambient logarithm agrees with the inverse by
injectivity. Composing that extension with a linear projection onto
\(\mathfrak n\) gives the smooth local formula for the inverse coordinates.
