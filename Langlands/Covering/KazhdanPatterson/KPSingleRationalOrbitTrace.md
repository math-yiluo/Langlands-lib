# Trace of an isolated regular elliptic rational orbit

`Langlands.TraceFormula.kpSingleRationalOrbitTrace` proves
`KPSingleRationalOrbitTraceStatement`. It is an internal variant of
`generalLinearSimpleTraceFormula` with a specified rational class and a trace class
hypothesis. In particular, regular ellipticity at a finite place is imposed on the
specified rational point alone.

Let $G=\mathrm{GL}_n$ over a number field $F$, let $H=G(\mathbb A_F)^1$ and write
$Γ$ for its rational subgroup. Use the split central torus data, Haar measures and
positive quotient of `PositiveQuotientTraceComparisonStatement`. Given a continuous
compactly supported adelic test $f$ with trace class integrated operator on the
positive quotient, write $f^1$ for its normalized positive-torus average. Fix
$r_0\in Γ$ regular elliptic at one finite place. Suppose that for each $q\in Γ$,
if some $H$-conjugate of $q$ has nonzero $f^1$ value, then $q$ is conjugate to
$r_0$ by $Γ$. For every `TwistedGeometricMeasures` at $r_0$ with identity twist,
the rational centralizer covolume is finite and the operator trace equals this
covolume times the orbital integral of $f^1$ at $r_0$.

## Proof

We follow `GeneralLinearSimpleTraceFormulaProof` for the passage to the norm-one
quotient. `positiveQuotientTraceComparison` transfers trace class and identifies
the trace with that of the integrated right regular action of $f^1$. The identity
twist induces the identity operator on the quotient. The singleton family with
representative $r_0$ covers the contributing classes by hypothesis.
`generalLinearNormOne_compact_closed` gives the compact centralizer quotient and
closed orbit, so `exists_isCompact_twistedSupport` gives the support condition for
`abstractSimpleTwistedTraceFormula`. The finiteness of the rational volume and the
integrability of the orbital function follow from `generalLinearEllipticCentralizer`.
Applying the abstract formula and `bundledGeometricTraceSum` reduces its sum to the
specified term. The family may include an orbit with zero orbital integral.
