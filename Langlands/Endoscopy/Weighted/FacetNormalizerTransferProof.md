# Transfer of normalizer realizations of cell targets

`Facet.normalizerTransfer` proves
[`Facet.NormalizerTransferStatement`](FacetNormalizerTransfer.md).
Suppose that \(m\) over \(F\) normalizes the split torus of the chart
apartment and realizes a cell target \(c\). The theorem gives a normalizer
\(m'\) over \(F'\) realizing **the same** \(c\), including its two maps
`c.move` and `c.outerMove` on the graded pieces.

The proof applies
[`normalizerTransfer_of_pairedMotion`](FacetNormalizerMotion.md) to
[`normalizerPairedMotion`](FacetMotionAssembly.md). The latter gives a
single partner \(m'\) whose motion agrees with that of \(m\) in the
chart and, after the respective inclusions, in the enclosing chart.
The reduction uses this agreement in two ways.

* Since \(m\) is integral, it fixes the base point \(v_0\). Carrying
  \(v_0\) to itself transfers to \(m'\), so `Chart.Base.points` gives
  integrality over \(F'\).
* In each chart the partner carries \(v\) to `c.target`, which gives the
  required lattice equivalences. For a lattice vector over \(F'\) with
  leading term \(a\) in the source grade, `Compact.range_eq` supplies a
  lattice vector over \(F\) with the same leading term. Paired motion
  preserves this equality after applying the two elements. The resulting
  leading term over \(F'\) is therefore the prescribed image of \(a\)
  over \(F\). The reduction applies `Chart.GradedMotion.of_partner` once
  for `c.move` and once for `c.outerMove`.

These three conditions give `c.Realizes i' m'`, and paired motion already
supplies the normalizer condition on \(m'\).
