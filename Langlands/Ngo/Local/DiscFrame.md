# Invariant coordinates in a frame on a geometric disc

Ngô §3.11 compares two parameters over a geometric disc. The common
étale torsor has a frame over the whole disc. In fact,
`EtaleRightTorsor.nonempty_discFrame` only needs a separably closed
coefficient field. Pull back a trivializing étale cover and take a point
above the closed point in one member. The fibre has a point over a finite
separable extension by `GaloisChartPoint.exists_separable_point`, hence
over the coefficient field itself. The henselian section theorem for smooth
morphisms lifts this point to a section over the power series ring.
Restrict the local frame along this section. `discFrame` chooses one such
frame.

`Cameral.FixedChart.discParam` is the homomorphism from the ground field
invariant ring obtained from the split coordinates of a twisted parameter
in any chosen frame. `regular_param` applies `ToralTwist.regular_chart`
to the inverse chart. On the punctured disc this identifies regularity
with landing in the basic open of the discriminant. Evaluating at the zero
prime of the Laurent series field proves that the discriminant power series
is nonzero in `discParam_regular`.
