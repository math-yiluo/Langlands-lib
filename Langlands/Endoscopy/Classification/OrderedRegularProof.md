# Mixed regular rows and generation of the ordered grids

`PacketTable.Transfers.orderedRegular` proves
[`OrderedRegularStatement`](OrderedRegular.md). Write \(M_t\) for the
grid of the pure test `pair t` and \(C\) for the group chart.

## Density on the auxiliary regular set

In `OrderedCuts.denseRows_of_mixed`, fix \(i,j\) and choose \(p,c\)
from the hypothesis. For each auxiliary regular point \(z\), put
\[
  A(z)(t)=c\,\mathrm{SO}_z(C.\mathrm{target}(t)).
\]
Thus \(A(p)(t)=M_t(i,j)\) for every \(t\), even if \(p\) lies outside
the matching rows.

By [`stableLocal`](../SimultaneousTransfer/StableLocal.md) each
coordinate is locally constant, so \(A\) is continuous for the product
topology. By [`strongDensity`](../SimultaneousTransfer/StrongDensity.md)
the point \(p\) belongs to the closure of the matching rows.
At a matching row \(\delta\), let \(d_\delta\) be the square root of
the projected discriminant, \(r_\delta\) the corresponding packet row
and \(a_\delta\) the nonzero chart scale. [`Transfer.matching`](../Transfer/MatchingProof.md)
expresses the stable value as \(d_\delta\) times the raw stable integral.
[`orderedOrbital`](OrderedOrbitalProof.md) expresses the diagonal grid
value as \(a_\delta\) times the same integral. The supported zero source
test suffices to apply this target identity. Hence
\[
  A(\delta)(t)=\frac{c\,d_\delta}{a_\delta}M_t(r_\delta,r_\delta)
  \qquad\text{for all }t.
\]
Continuity places \(A(p)\) in the pointwise closure of these scaled
diagonals, which proves `DenseRows`.

## From a source span to the full grid

`OrderedCuts.gridSpan_of_source` assumes `Realizes`, `DenseRows` and generation of
the supported source space by supported tests admitting a matching
ordered pair. If a generator \(f\) matches \(t\), its source orbital
values agree with the diagonal of \(M_t\). Since the entries of \(M_t\)
factor into positive and negative orbital values,
\[
  M_t(\delta,j)M_t(i,\delta)=M_t(i,j)M_t(\delta,\delta).
\]
The supported test \(M_t(i,j)f\) therefore witnesses `Rectangular` at
\(i,j\). This puts \(M_t\) in the span required by `GridSpan`.

Let \(P\) consist of the elements of `connectedProducts` whose grids
lie in that span. By linearity, the diagonal image of \(P\) contains
the source orbital values of every supported test. Thus for any
\(k\) in `connectedProducts` satisfying `InImage`, there is \(w\in P\)
with the same diagonal. [`DenseRows.separates`](OrderedProjectionProof.md)
applied to \(w-k\) gives equality of the full grids.

`orderedRegular` applies the two results in sequence. The first half of
[`orderedMatching`](OrderedMatchingProof.md), using `orderedOrbital` and `Transfer.matching`, gives
`Realizes` from the group chart. For a reference chart with `Generated`,
[`ReferenceChart.generates`](LocalReferenceImage.md) spans the supported source space by tests
satisfying `OverlapTest`. Forgetting the principal image conditions on
the two factors of the matching pair gives the generators needed by
`gridSpan_of_source`. The charts are related only through the given
matching relation on supported tests, so their row sets may differ.
