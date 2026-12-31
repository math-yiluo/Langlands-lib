# Finite comparisons inside a fixed family

Fix real and finite places, nonsquare local parameters and the orbital
data of `MixedProductSampling`. For any family `P` of finite sums of mixed
source tests, `Mixed.Samples` says that agreement of two source expansions
on the selected members `P (R i)` implies agreement on every `P x`, provided
both satisfy `TraceSupport U V`. Here `U` bounds the regular half-traces and
`V` bounds the finite trace tuples for every signed central term, after
adding coefficients on each fibre.

`exists_references` selects such indices in the family, of number at most
\[
  |U| + |J|\,2^{|I|}\,|V|.
\]
The index set of `P` can be infinite or empty. No spanning hypothesis on
`P` is needed. The conclusion only concerns agreement on that family.
The proof applies `sample_span` to the functions obtained by summing the
entries `traceEntry` against `P x`. Linearity in the function being summed
and `Submodule.map_span` give `sample_sums`. Then `orbitalExpansion_mem`
places both expansions in the required span.

`TargetTraceSupport U V π b' c` imposes the regular half-trace bound on
`b'` and the finite trace bound on each singular mass after collecting
the labels over `π`. By `calibratedOrbits_iff`, the associated signed
coefficients are scalar multiples of the collected masses. Scalar
multiplication commutes with pushing forward and cannot enlarge support.
Thus `TargetTraceSupport.calibrated` gives the source bounds for those
coefficients.

With at least one real place, a globally nonsquare parameter and an open
window, assume `RegularAgreement` between `P x` and `Q x` for every `x`.
`Samples.compare_iff` says that the source and target expansion values
agree throughout the family exactly when they agree on the selected
indices. Their coefficients are independent, subject to the respective
support bounds. The proof uses `existsUnique_calibratedOrbits` to produce
an auxiliary source expansion from the target coefficients alone.
`regularAgreement_iff_expansions` identifies its values on `P x` with the
target values on `Q x`. This leaves two source expansions to compare by
`Samples`. The finite reduction does not assert regular agreement away
from the selected indices.
