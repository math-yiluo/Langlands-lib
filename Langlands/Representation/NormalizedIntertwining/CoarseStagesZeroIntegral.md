# Convergent integrals at zero outer parameters

`exists_intertwiningIntegral_coarseStages_zero` compares the standard integral for
a permutation of whole coarse blocks with the standard integral on the
refinement at real inner exponents. The coarse inducing representations are
the normalized inductions of the inner blocks, and the outer parameter is
zero. The comparison uses the same additive Haar measure for both integrals.

`coarseStagesZeroIntegralMap` conjugates an intertwiner by the refinement
equivalences at outer zero. To apply it to the fine integral, the proof uses the
equality between the refined parameter at outer zero and the flattened inner
parameter. The refinement integral theorem identifies the conjugated map as a
coarse integral. The source and target equivalences at outer zero become the
corresponding induction-in-stages equivalences because the slot maps are
identities, as can be checked by evaluating sections and applying the identity
law for tensor maps.
