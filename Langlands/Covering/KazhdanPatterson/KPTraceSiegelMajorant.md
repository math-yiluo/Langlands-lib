# Norm-one Siegel estimates for KP trace smoothing

`TraceSiegelDecay` tests a complex function on the KP automorphic quotient
at representatives whose linear projection lies in the norm-one part of a
Siegel chart. It asks for bounds by a constant times the square root of
the modulus divided by any natural power of the logarithmic height. The
constant can depend on the function, chart and power.

`exists_traceSiegelMajorant` produces a continuous real function on the KP
quotient of absolute value at least one, square-integrable for the given
finite nonzero right invariant measure. Its absolute value dominates all
functions with this decay up to individual multiplicative constants.

For each point over the class of a norm-one element $x$, first choose a
norm-one representative. Its projection differs from $x$ by a rational
left translation. Multiplying by the rational lift adjusts the projection
to $x$ while leaving the point unchanged. This verifies the fibre condition
of `exists_fibreSiegelMajorant`, using that the logarithmic height is at
least one. Pull back the resulting common bound. The measure identity of
`exists_kpTraceQuotientProjection` preserves square integrability up to a
finite positive scalar.

For a fixed label, `traceLevelSmoothing_of_siegelDecay` applies the smooth
image criterion with this same majorant at every level, assuming the smooth
representatives in the label have the indicated decay. Alternatively,
`TraceChamber.smoothing_of_siegelDecay` requires this estimate just for the
selected constant terms. It uses `TraceChamber.smoothing_of_mainTerm` to
absorb the bounded remainder. Both results are conditional on the respective
pointwise estimates.
