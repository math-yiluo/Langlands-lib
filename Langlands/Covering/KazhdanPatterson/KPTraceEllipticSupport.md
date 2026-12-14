# Local elliptic support for central test operators

`kpTraceEllipticAt v p f` requires the projection of each point where the test
is nonzero to be regular elliptic at the finite place $v$. Here $p$ maps to
the determinant norm-one group. This condition is useful for applying
`kpTraceMatchedTests.operatorComparison` after a central cutoff.

For positive rank and surjective $p$, the composite with evaluation at $v$
is onto by `kpTracePlaceProjection_inclusion`. Thus every central element maps
to a central matrix, hence a scalar. By `kpTrace_elliptic_scalar_iff`, if the
projection of a point fails to be regular elliptic, every central translate
of that point has test value zero. Integrating with any weight gives
`kpTraceEllipticAt.average` and, with the cutoff and character combined as a
single weight, `kpTraceEllipticAt.cut`.

For a rational embedding compatible with $p$, a nonzero test value on a
conjugate implies regular ellipticity of the local image of the rational
matrix itself by conjugation invariance. `TraceFormula.isRegularElliptic_of_map`
then gives regular ellipticity over the number field. This proves
`kpTraceEllipticAt.rational`.

`kpTraceMatchedTests.operatorComparison_of_ellipticAt` applies these deductions
to the identity map and to the split-centre quotient projection. It compares
the traces of the cut operators given the operator trace hypotheses, compatible
Haar measures, anti-genuineness and matching of the full central averages.
The local support hypothesis concerns the original tests before averaging.
