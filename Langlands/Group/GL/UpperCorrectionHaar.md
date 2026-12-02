# Haar moduli of Borel intersections in \(\mathrm{GL}_r\)

For the upper triangular Borel \(B\) and upper unipotent group \(U\),
`upperCorrection F w` is \(U\cap wBw^{-1}\), where \(w\) is represented by
its permutation matrix. `upperRootProduct F w t` is
\[
  \prod_{\substack{i<j\\w^{-1}(i)<w^{-1}(j)}} |t_i|_F/|t_j|_F
\]
for a family \(t\) of field units. The absolute value is the normalized local
absolute value. `closedNormalizerCharacter_upperCorrection` computes the
Haar character of diagonal conjugation by specializing
`Geometric.correctionSubgroupDiagonalHaar` to singleton blocks and the inverse
permutation. `mulEquivHaarChar_eq_upperRootProduct` transports the formula
to a topologically isomorphic subgroup with the corresponding automorphism.

The identity permutation recovers \(U\). The product formula of
`PermutationConjugateUnipotent` shows in `upperRootProduct_one_mul_comp`
that the moduli on \(U\) at \(t\) and \(t\circ w\) multiply to the square of
the modulus on the intersection at \(t\). If the two \(U\)-moduli are \(a,b\)
and the intersection modulus is \(c\), `sqrt_inv_mul_div_mul_sqrt_eq_one`
then gives \(a^{-1/2}(a/c)b^{1/2}=1\).
This derives the cancellation needed for the normalized geometric lemma at
the upper triangular parabolic from the diagonal Haar formula.
