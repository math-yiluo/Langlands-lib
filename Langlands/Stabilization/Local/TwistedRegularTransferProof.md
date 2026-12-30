# Evaluating the compact transfer sum

`twistedRegularTransfer` proves
[`TwistedRegularTransferStatement`](TwistedRegularTransfer.md) for
a measured pair under the orbit transport and character laws.

## A common set of labels for one lift

Choose a finite set of regular points whose orbits carry the source
form \(d\). Its image \(W\) under the parameter is finite. By conjugation
invariance, a test vanishing over \(W\) vanishes on those orbits. Hence
\(d\) is supported over \(W\). With the matching of labels from the
measured pair, `twistedParameters` supplies a tuple transferring to
\(d\) with each entry supported over the inverse image of the same
\(W\) under its auxiliary parameter. This gives support over labels
of ambient-regular points without requiring regularity of every point
in an auxiliary fibre.

## The identity for every supported lift

For a fixed compact test \(f\), put \(q=\theta(f)-\theta^{\mathcal E}(f)\).
Choose a linear extension \(B\) of evaluation to almost compact classes
using `Epsilon.evaluation`. Compare two linear forms in \(d\). One
is the invariant defect \(I^{\mathcal E}(d,f)-I(d,f)\). The other is
\[
  \mathrm{link.compact}(d,f)-{}^c I(d,\mathrm{top}(f))+B(d)(q).
\]
Their difference kills each normalized regular evaluation by
`twistedMeasuredDefect` and the regular evaluation law for \(B\).
Its kernel therefore contains the span that `twistedRegularSpan`
identifies with the regular geometric space under the two orbit laws.

By `twistedSupport`, the underlying geometric distribution belongs
to the support space required by the evaluation law. Thus
\(B(d)=\sum_a d\circ\operatorname{component}_a\), with finite support
as a family of linear forms before testing on \(q\).

`twistedMeasuredDescent` chooses the auxiliary rows \(J\) once. For
any tuple \(b\) transferring to \(d\) and satisfying `Carries`, it
identifies the compact endoscopic term with `C.E.weighted J b f`.
This step permits a different finite subset of `R.locus` for each
entry of \(b\). Substitution proves the formula for all these lifts.

## Equivalence when the theta maps agree

The inverse bottom identification is linear, so theta equality gives
\(q=0\). In Haar coordinates `sourceStabilityLaws` converts regular
invariant agreement to equality of the two invariant forms. The
formula then gives equality of compact forms for every supported lift.
Conversely, every label in the set \(W\) above belongs to `R.locus`
by `R.regular`. Applying compact comparison to that lift makes the
invariant defect zero for each regular \(d\), which gives the measured
identity by the same coordinate criterion.
