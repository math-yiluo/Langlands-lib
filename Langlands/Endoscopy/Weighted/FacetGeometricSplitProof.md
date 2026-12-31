# The split clause for the geometric descent model

`geometricSplit` proves `GeometricSplitStatement`, the specialization of
`TameSplitStatement` to `geometricModel`. Under the one-chart hypotheses,
suppose the chart torus contains the geometric points of a maximal split
torus of `C.G`. Let `L` descend a standard geometric grading `Γ`.

The proof applies `geometricSplit_of_pieces` to two results about the
identity component of `L.C`.

* `geometricInvariantTorus` gives a closed split subtorus `S` of rank
  `Module.finrank ℤ t.invariantDirections`. For each cocharacter of `S`,
  it supplies a `t.weight`-invariant integral direction `ℓ`. On every
  grade `d`, the weight-two and weight-at-least-three conditions on
  `L.lie d X` are equivalent to `t.weightTwo v d ℓ X` and
  `X ∈ t.higher v d ℓ`, respectively.
* `geometricResidualSplitRank` bounds the split rank of the identity
  component by the split rank of `C.G` over the local field.
  `geometricSplitRank_of_residual` combines this with
  `Chart.splitRank_le_finrank_invariantDirections`, which uses the
  realization of the transport and the maximal split torus hypothesis.
  Thus the split rank of the identity component is at most the rank of `S`.

With this bound, `isMaximalSplitTorus_of_splitRank_le` gives maximality
of `S`. The same cocharacter conditions therefore witness `L.Split`.
