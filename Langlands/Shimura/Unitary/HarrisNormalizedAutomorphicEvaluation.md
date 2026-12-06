# Evaluation of automorphic tensors in the real sign frames

`normalizedSignChartRepresentative` uses the chosen representative of the
real sign class and keeps the finite coordinate of the double-coset
representative. The right-level relation gives the same double coset.
`normalizedRealFrame` sends a unitary coordinate \(u\) at a sign \(s\)
to the product of the chosen real representative of \(s\) with the
unitary inclusion of \(u\). The real transition law from
`HarrisNormalizedSmoothTransport` describes left multiplication in these
coordinates.

For fixed-level automorphic forms of positive real central character
\(\chi\) and a complex representation \(\tau\) of the real similitude
group, `normalizedAutomorphicEval` sends \(f\otimes w\) to
\(f(x,g)\tau(x)w\). The finite right level leaves this value unchanged.
Left multiplication by a rational similitude acts on the value through
its real coefficient action, by left invariance of \(f\) and the
representation law.

If positive real scalars act on the coefficients by \(\chi^{-1}\), their
action on the two tensor factors cancels. Multiplying the normalized
real coordinate by the positive square root of the absolute multiplier
restores the real component of the rational diagonal. The cancellation
therefore gives the transformation law for evaluation in the sign
frames under the normalized rational action.
