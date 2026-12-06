# Weighted continuity of square-integrable periodization

Let \(\Lambda\subseteq\Gamma\) be subgroups of a second-countable topological
group, with \(\Gamma\) discrete. Use the quotient measures induced by the
same left-invariant measure. A measurable left \(\Lambda\)-invariant set
\(B\) defines a weight on the source quotient by counting the cosets of
\(\Lambda\) in \(\Gamma\) that move a point into \(B\).

`ComplexPeriodizationBandL2Statement` assumes this count is finite
everywhere. For a measurable left \(\Lambda\)-invariant summand supported
in \(B\), its complex periodization has \(L^2\) seminorm on the target
quotient at most the source \(L^2\) seminorm with the count as density.
`eLpNorm_complexPeriodization_sub_le` gives the same estimate for two
summands supported in the common band.

The periodization descends measurably by countability and left invariance.
The norm of the complex sum is bounded by the sum of the norms, to which
`periodizationSquareIntegralBound` applies. The density formula and a
square root yield the seminorm bound. The finite count gives finite
support for each sum, so periodization commutes with the difference of the
two summands.
