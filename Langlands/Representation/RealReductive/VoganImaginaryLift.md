# Extending zero-Levi roots to the ambient Cartan

The cuspidal realization and its relationship to character data are described
in D. Vogan, *Representations of Real Reductive Lie Groups* (1981), Definition
6.6.11 and Lemma 6.6.12, printed pp. 418–419. For the comparison in Theorem
6.6.15, pp. 420–421, one needs to pass from the compact Cartan of the zero
Levi to the full Cartan. The following are internal calculations for the
complex weight spaces in `CuspidalPresentation`.

`zeroLeviComplex_eq` identifies the complex inclusion of the chosen matrix
realization with the inclusion in `CartanLeviRoots` on pure tensors and
hence everywhere. This gives injectivity. Its image commutes with split
vectors because the real zero Levi centralizes the split part.

`extendWeight` first projects to the compact part, then uses a linear left
inverse of the inclusion to evaluate the local weight. Compact real Cartan
vectors lift by `compactLie` of the presentation. The projection fixes the
image and kills the split vectors. Consequently extension restricts back to
the original weight, and extension after restriction recovers any imaginary
root by the compact and split decomposition.

Assume the split part of the pair is the split part of the ambient Cartan.
On the image of a local weight space the compact directions act by the
original weight and the split directions act by zero. Thus every local root
extends to an imaginary root. Conversely, `lift_imaginary` applies
`ParabolicPair.exists_zeroLeviComplexInclusion_eq` from `CartanLeviRoots`
after restriction to the real Cartan. Injectivity reflects the weight-space
equations, and a nonzero vector lifts to a nonzero vector. This proves that
every imaginary root restricts to a local root. Finally `inclusion_coroot`
transports the bracket of opposite root vectors and the normalization at 2.
