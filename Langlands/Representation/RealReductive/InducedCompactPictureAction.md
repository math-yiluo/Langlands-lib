# The integrated action in compact coordinates

For a smooth normalized induced vector \(F\) and a compactly supported
continuous weight \(f\) on \({}^{0}G\), the integrated orbit restricts
to the continuous profile
\[
 k\longmapsto\int_{{}^{0}G} f(g)F(g^{-1}k)\,d\mu(g).
\]
The Lean definition is `ParabolicPair.integratedInductionCompactProfile`.
Continuous evaluation gives the displayed formula.
`ParabolicPair.toLp_integratedInductionCompactProfile` commutes
the continuous map into \(L^2(K)\) with the Bochner integral and uses
`ParabolicPair.normalizedInductionRep_embed` to identify the resulting
class with the Hilbert integrated action on the restriction of \(F\).

For finite-dimensional inducing space, let \(B_f\) be
`ParabolicPair.inducedCompactPictureKernel`. The theorem
`ParabolicPair.exists_pos_integral_inducedCompactPictureKernel` gives a
positive scalar \(c\) such that the profile at \(k\) is
\[
 c\int_K B_f(k,k')F(k')\,dk'.
\]
The scalar depends on the chosen Haar measures of the zero group, the
Levi slice and the nilradical. The compact factor has probability Haar
measure.

The proof uses the forward Haar formula in
`ParabolicPair.exists_pos_eq_smul_map_inducingSliceCompactMul`.
Left invariance translates this formula by \(k\), and inversion of the compact
factor gives \(g=kzn{k'}^{-1}\). Thus \(g^{-1}k=k'(zn)^{-1}\), and inducing
covariance gives \(F(g^{-1}k)=I(zn)F(k')\), where \(I\) is the
inducing representation. `exists_pos_map_and_integral_inducingSliceVector`
uses Fubini's theorem to express this vector integral with the Levi and
nilradical integrals inside the compact integral for arbitrary inducing
dimension. In finite dimension, continuous evaluation of an operator on
\(F(k')\) then gives the kernel formula. This is the kernel
calculation underlying Knapp, *Representation Theory of Semisimple
Groups: An Overview Based on Examples* (1986), Chapter X, §3,
pp. 347–350.

`exists_pos_map_and_integral_inducedCompactPictureKernel` gives both the
orbit integral and the forward Haar formula for the same scalar \(c\).
