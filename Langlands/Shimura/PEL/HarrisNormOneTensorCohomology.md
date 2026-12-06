# Cancellation of the split scalar on a Harris constituent tensor module

The relative cohomology of a multiplier-one constituent can be computed with
the multiplier-one pair under the central character and dual infinitesimal
character hypotheses. The equivalence `normOnePairCohomologyEquiv` restricts the
tensor of the constituent's finite vectors and the algebraic coefficients.

The positive scalar acts on the two tensor factors by inverse values of the
same central character. For the Lie action, the split scalar generator is central
in the complex Lie algebra by its matrix coordinates. Its image in the enveloping
algebra is central by `ι_mem_center_of_lie_eq_zero`. Evaluating
`HasDualInfinitesimalCharacter` on that image gives the same scalar action on
the finite vectors and on the dual of the coefficient module. The dual Lie action
is the negative transpose, so separation by linear functionals gives opposite
scalar actions on the finite vectors and the original coefficient module.
The tensor Lie action of the generator is therefore zero. These two cancellations
supply the hypotheses of `harrisNormOneRelativeCohomologyEquiv`.
