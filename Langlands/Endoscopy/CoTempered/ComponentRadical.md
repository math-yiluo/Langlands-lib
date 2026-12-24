# Reduction of stable cell identities to the common Levi

This internal argument isolates the modulus calculation on a Levi in the
stable cell criterion for AGIKMS Appendix B. It uses positivity of the
Haar character and compact containment for the radicals.

`IsPositiveSmooth` requires a complex character to be obtained from a
positive real character with open kernel. The condition passes through
continuous pullback. Such a character kills a subgroup in which every
compact set lies in a compact subgroup by
`positiveCharacter_eq_one_on_compactLimit`. The relative Haar ratio of a
split orbit has this form by `isOpen_ker_splitKernelHaarRatio`.
`StableCell.ratio_positive` pulls it back to the refined parabolic.

`StableCell.sourcePoint_radical` assumes the refined radical lies in the
product of the part of the target Levi conjugate into the kernel of the
source projection and the target radical. Projection of this product to
the target Levi recovers its first factor. The subsequent conjugation
and source projection therefore yield one.

`CellData.atFaceOfLevi` assumes a stable cell, the ambient refinement
tests, compactness of the refined quotient, a semidirect decomposition
of the refinement, the radical containment above, compact containment
on both radicals, and the source image identity. It requires positivity
and smoothness of the inducing and combined characters and that the
prescribed point map sends the refined radical into the source radical.
Under these assumptions the point and scalar formulas on the Levi suffice
for `CellData.AtFace`. The proof factors an element as a radical element
times a Levi element. The radical contribution disappears from the scalar
formula by positivity and from the congruence modulo the source radical
by the point map hypothesis and `sourcePoint_radical`.
