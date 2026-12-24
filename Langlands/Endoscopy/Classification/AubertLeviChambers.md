# Levi coordinates for the chamber tests

`OrbitModel.chamber` takes the rational part of a geometric Levi set
and pulls it back to the analytic Levi. The sets are those used by
`MeasuredMotionStatement` in `LocalPrincipalMotion`.

`LeviModel.image_chamber` identifies their images in the ambient group.
In an analytic descent the inclusion of the twisted space agrees with
the group inclusion. The point identity of the Levi model therefore
compares this map with the rational twisted inclusion. Surjectivity of
the Levi coordinates and injectivity of the ambient coordinates give the
reverse set inclusion.

`PinnedChambers.ofModels` applies this identity to the source and each
target Levi. The geometric chamber conditions, disjointness of the target
entry conditions and the pinned torus comparison then give
`PinnedChambers` on the analytic images.

`CentralRay.ofNormLine` uses a pair of these same Levi models. It
specializes `MeasuredMotionStatement` at the $k$-th power of the
one-step parameter, assuming `FullMeasures`, `TorusMeasures`, the
centrality conditions and `NormLine` there. Together with
`CentralParameter.OnChambers` this produces the required `CentralRay`
on the analytic sets. The transfer factor comparison and measure
compatibilities remain explicit hypotheses.
