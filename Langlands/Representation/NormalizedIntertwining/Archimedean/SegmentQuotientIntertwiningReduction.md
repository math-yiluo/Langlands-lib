# Reduction of the pointwise comparison for segment quotients

`segmentQuotientIntertwiningAtPointReduction` proves
`SegmentQuotientIntertwiningAtPointStatement` from the segment realization
and the two comparison inputs of `SegmentQuotientIntertwiningInputs`, for
both the real and the complex parameter systems.

Segment realization gives a value of the reversal operator at the point in
question. The given and canonical source embeddings have the same image
there. The compact-picture alignment of `PresentationDescent` gives an
automorphism at every parameter and makes its action constant on the
charts. Precomposition by this automorphism aligns the given restricted
normalized presentation with the canonical source embedding.

The unnormalized comparison supplies a coarse unnormalized presentation
with commuting numerators and the restricted fine denominator. On the
common open set where the denominators and the entire normalizing
numerator are nonzero, clearing denominators puts the aligned numerator
in the image of the target embedding. The compact-picture descent gives a
coarse numerator with the same denominator. Its normalization identity
holds everywhere by the identity theorem, after multiplying its
denominator by the entire unit in the scalar comparison. The modified
denominator remains nonzero at the point of holomorphy.

For arbitrary specified values, the construction uses the same coarse
parameter list as the specified coarse presentation. Presentations with
that list have the same value wherever both are regular. Indeed their
unnormalized witnesses can be put in common, and the same normalization
identity gives equality with denominators cleared by the identity
theorem. The value of the descended presentation therefore gives the
desired equality with the source automorphism and the target embedding
scaled by the unit's value.

The argument formalizes the passage from the restriction of the
fine normalized operator to the coarse one in Mœglin and Waldspurger,
*Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), §I.10, p. 639.
