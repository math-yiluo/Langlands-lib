# Isolating the trace on a prescribed cuspidal source

`KPTraceCoverData.HasIsolatedTrace` records a summable family of traces $w_j$
of the same full test factors on a sector of summands, together with the
identity

$$
\sum_{j\, :\, \text{lift of } S\text{ outside }V} w_j=z.
$$

Here the condition means that the finite-place global lift holds at every
finite place outside $V$. The family is indexed by all the given summands,
so one retains the other weights as well.

## Comparison

Both pointwise and orbital matching at infinity suffice. The chosen condition is preserved under each finite word insertion.

`HasEllipticMatchingFactors.isolatedTrace` derives this identity for a
cuspidal source $S$ trivial on the split centre, with $z$ the trace of the
compression of the ordinary operator to the closure of $S$. The covered
weights are the discrete compression traces in the prescribed genuine
central sector. This is a consequence of the word comparison and spectral
isolation results.

The assumptions include rank at least two, spherical orbital transfer,
restricted full products matching with a common regular elliptic place in
$Y\subseteq V$, unit pairs and tame targets outside $V$, and the indicated
central character and measure compatibilities. In particular the covered
Haar measure pushes forward to the linear measure from the norm-one adelic
homeomorphism. One needs a linear trace-class cut with cuspidal image, a
covered trace-class cut and a sector expansion.

`HasOutsideUnits.linearFixed` gives the spherical image needed by
`kpTraceLinearOperator.wordTraces`. Compare with the covered words using
`HasEllipticMatchingFactors.outsideWordTraces`. The covered invariance from
`HasOutsideUnits.cover` permits `HasOutsideWordTraces.isolate` to select the
source by its outside parameters. `RealizesCut.sectorWeights` gives the full
summable family and identifies the summand traces. Finally,
`kpLinearTraceWeight_apply` at the index of $S$ evaluates the selected
ordinary weight with constant zero norm parameter. No ellipticity condition
is imposed on the summands inside $V$.
