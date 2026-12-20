# Equivariance of the split comparison

Let $j$ be a split cameral comparison for the adjoint action. Assume the section is equivariant for a pinned lift $d$. Apply $d$ to the centralizer point, compare over the changed test, then transport the fixed point back by $d^{-1}$. This defines `turnComparison`, natural by the naturality of both transports and of $j$.

The resulting comparison satisfies the same normalization on regular toral tests. Indeed the changed toral lift remains regular by invariance of the discriminant, and the pinned lift carries its tangent and conjugator to the required new ones by functoriality of the adjoint action. Given the torus point furnished by $j$ there, apply the inverse torus automorphism to it. The pinned inclusion square gives the conjugation identity. Its character values agree with the comparison because the character action is the weight action and evaluation commutes with transport, as checked on pure tensors.

Assuming the uniqueness clause for $j$, `comparison_pinned` therefore identifies the transported comparison with $j$ on every test, without requiring the test itself to be regular.
