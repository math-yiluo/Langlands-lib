# Finite support conditions for the joint trace expansion

`KPSectionTensorSupport` imposes two conditions on a pair of families.
At one finite place, nonzero linear values have regular elliptic $n$th
power and nonzero covering values have regular elliptic projection.
For finite sets $S,T$ with `IsKPSectionPowerDetector n S T`, nonzero
covering values have integral projection outside $S$ and projected
determinant an $n$th power at every place in $T$.

`KPSectionTensorSupport.rational` uses the local support of each split
average. On a rational orbit, the powered linear coordinate and the
projected cover coordinate are conjugates of the corresponding rational
matrices over the completion. Regular ellipticity descends by
`TraceFormula.isRegularElliptic_of_map`. For the cover, the same description
at all finite places supplies integrality up to conjugacy outside $S$.
The determinant is invariant under conjugation, so the tests at $T$
suffice for `IsKPSectionPowerDetector.determinant_pow` to give a rational
$n$th root of the determinant.

`kpSectionTensorPair_of_factors` obtains the analytic hypotheses on the
full tensors from the restricted product bounds and identifies the tail
using genuineness. `kpSectionTensorTrace_of_support` then takes the two
operator traces for compatible Haar measures and assumes the matching of
infinite slices. The normalized split averages are continuous and compactly
supported, and the covering average is anti-genuine. Applying
`kpSectionOperatorExpansion` gives the joint geometric expansion used in
the tensor comparison for Theorem 19 of Flicker and Kazhdan,
*Metaplectic correspondence*.
