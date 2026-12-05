# Matrix coefficients on the two multiplier components

The norm-one group in the Harris real tests consists of the real points whose multiplier has absolute value one. `normOneUnitary` is the kernel of the actual multiplier on this group. Its multiplier is one, so it is the open subset where the real multiplier is positive. The quotient embeds into the two values of the multiplier, which gives the index bound. The measurable structure is Borel, and the inclusion pulls Haar measure back to Haar measure. The measurable embedding identifies the corresponding `MemLp` condition with `MemLp` for the ambient measure restricted to this subgroup.

`RealRepresentation.isTopologicallyIrreducible_normOne` from `HarrisKottwitzRepresentationEquivalence` applies the factorization `scalarPoint_mul_normalized`. On a representation with central character, the scalar factor acts by a complex scalar. A closed submodule invariant under the norm-one action is therefore invariant under every real point, so ambient irreducibility applies.

`RealRepresentation.memLp_normOneAction_of_memLp_normOneUnitary` assumes the coefficient condition on the multiplier-one subgroup for all Hilbert vectors. If a point of multiplier minus one exists, its left translation takes the first component onto the second and pushes the restriction of Haar measure forward to the restriction on the second component. Unitarity gives
\[
  \langle x,\pi(tg)y\rangle = \langle\pi(t^{-1})x,\pi(g)y\rangle .
\]
Thus the subgroup hypothesis also controls the second component, with the translated first vector. Adding the two restricted measures proves the result for the ambient Haar measure. If the multiplier is always one, the subgroup is the whole norm-one group. The argument derives the transfer directly from the split-centre normalization, the two multiplier values, and left invariance of Haar measure.
