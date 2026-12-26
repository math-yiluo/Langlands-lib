# Applying shell descent in signed matrix coordinates

The proof of `signedShell` takes the moving space to be the self-adjoint matrices. The sum of this space and the given image of the fixed Lie space maps bijectively to the matrix algebra by the half-sum and half-difference projections. The signed adjoint on this sum is the negative of the reflection in the moving coordinate.

`involutionExponential` supplies an ambient chart and `exponentialBounds` gives first-order addition. The given subgroup chart agrees on the fixed axis near zero since the two exponential formulas agree after the faithful inclusion. Near zero on the moving axis the anti-automorphism fixes the exponential term by term, giving the required inversion identity. Conjugation on overlaps follows from the ambient chart construction and, for the supplied subgroup chart, the compatibility of the exponential with the conjugating algebra automorphism.

Transport matrix conjugation to the product by the sum equivalence. Pull back the trace pairing along the same equivalence. Invariance follows from cyclicity, and orthogonality in `signedTrace` identifies the restriction against the fixed axis. The fixed action preserves additive Haar measure by `RadicalUnimodular.det_sq_one` and the linear change of variables formula. Apply `nilpotentFiber` to the full matrix space and pull its invariant back along the equivalence. Its fiber on the fixed axis is exactly the nilpotent cone of the given embedding.

These data give all chart, action and pairing hypotheses of `twistedShell`. The assumed contraction and commutator lifts, orbital data and twisted push then give the claimed expansion for the original fixed chart.
