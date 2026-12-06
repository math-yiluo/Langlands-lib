# The Casimir on the imaginary line of a Harris compact picture

At the imaginary relative parameter \(it\), differentiation along the real split
one-parameter subgroup gives the evaluation eigenvalue \(h+it\), where \(h\) is
the fixed split exponent before applying the relative twist. Differentiation
along the real positive directions gives zero after evaluation. The complex
span of those directions contains the Witt-positive Lie algebra.

`harrisCompactPictureCasimir` combines `harrisSplitCovariance` and
`harrisPositiveCovariance` with `harrisActualWittCasimirEvaluation`. Its hypotheses
give orbit derivatives in a normed model of the vectors, covariance after a
continuous linear evaluation, nonvanishing of that evaluation on those vectors,
and the scalar \(\mathrm{levi}\) for the projected Levi Casimir after evaluation.
The scalar of the actual Witt trace Casimir, whenever it acts by a scalar, is then
\[
  \tfrac12(h+it)^2-(r+1)(h+it)+\mathrm{levi}.
\]

`harrisBasicFamilyCasimir` applies the result to the given Lie action on the
compact-finite part of every imaginary constituent of a one-dimensional
`BasicTraceFamily`. It allows the action on the normed model, the linear map of
compact-finite vectors into it, and the continuous evaluation to vary with the
constituent. The fixed \(h\) and \(\mathrm{levi}\) give a single degree-two
polynomial for the family. Evaluation at the unique coordinate is injective on
the real parameter space.
