# Central averaging and twisted matrix coefficients

`CompactTransfer.centralTrace` proves `CentralTraceStatement` by the
Weil integration formula for a closed subgroup.

## Measures

The real reductive group is locally compact by its Lie charts and
second countable by its linear realization. Its Haar measure is right
invariant by `RealReductiveGroup.isMulRightInvariant_of_isHaarMeasure`.
Closedness of the subgroup gives local compactness there too, and the
Haar measures are regular. The assumption of right invariance on the
subgroup permits the use of `QuotientIntegration.compatibleMeasureExists`.

## Comparison at the operator level

The ordinary twisted trace uses the measure pulled back to the top
subgroup. The inclusion is a measurable embedding onto the full group,
so pushing this measure forward recovers the given Haar measure. This
rewrites both integrability and the vector integral on the full group.

Fix vectors \(x,y\), write \(v(g)=\pi(g)B_\delta x\), and set
\[
 a(g)=f(g\delta)\langle y,v(g)\rangle.
\]
Both \(a\) and \(g\mapsto f(g\delta)v(g)\) are continuous with compact
support. The central action gives \(v(cg)=\chi(c)v(g)\), so the orbital
average of \(a\) at \(Cg\) equals
\(F(g\delta)\langle y,v(g)\rangle\). Compatibility of the quotient
measure makes this average integrable with integral \(\int_G a(g)\,dg\).
Moving the inner product through the vector integral gives precisely
\[
 \left\langle y,\int_G f(g\delta)v(g)\,dg\right\rangle.
\]
This supplies the quotient coefficients for any ordinary integrated
operator. Conversely, a descended coefficient must equal the orbital
average, as the quotient map is onto. Equality against every \(y\)
identifies the value of the operator on \(x\) with the ordinary integral.
Thus the same operator witnesses both trace relations, including its
trace class property and scalar trace.

## Compact types

Given an auxiliary test, `centralTests` supplies a lift in the same
sum of left compact types. `Central.compare` transfers its nonzero
quotient trace to this lift. Applying `trace_detects` gives an allowed
compact constituent of the ordinary action.
