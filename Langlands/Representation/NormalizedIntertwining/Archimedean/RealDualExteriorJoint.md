# Isolating two exterior translations at once

`SingleTranslation.RealDualExteriorJoint` treats a segment of length $k+1$
and a singleton with respective unitary rank-two data $d,e$ and centers
$s_i,s_j$. Both have `ExteriorStepEntry` data for the given original and
raised blocks. Assume
\[
 \Re s_j-\mathrm{weight}(e)/2 \le
 \Re s_i+k/2+\mathrm{weight}(d)/2 \le
 \Re s_j+\mathrm{weight}(e)/2.
\]
For any enumeration of the sum of their original spectra, the shifted dual
exterior tensor of degree $k+2$ and trace shift $1/2$ satisfies
`DualExteriorIsolation`. Thus the two degrees are $k+1$ and $1$, and the
block characters equal those specified by `centeredPairParameter`.

This criterion follows from `ExteriorUpperBound`. Shift each bound by its
center. The largest target real part is at the upper singleton exponent,
one below the raised and shifted singleton top. Hence the singleton must
consume at least one degree and supply this target exponent. Cancel one
copy of it. By the other endpoint inequality and positivity of the long
block's weight, all remaining real parts are at most the long block's
target upper real part. Applying its upper bound now forces at least $k+1$
degrees. Equality holds in both bounds by the total degree. The equality
cases determine both shifted multisets. Removing the shifts and applying
`centeredPairParameter_strings` identifies the central characters.
