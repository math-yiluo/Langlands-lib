# The twisted transfer over a disc with a common frame

In Ngô §3.11 the ambient parameter is the image of the endoscopic
parameter. Pull the endoscopic parameter back from \(K[[t]]\) to
\(L[[t]]\). Suppose a frame of the common torsor has been chosen there,
and let \(d\) be the coordinate map of the endoscopic parameter in this
frame, still using the invariant ring over the ground field \(k\).

`HasTransfer.framedSquare` applies `AffineChart.pointIso_transfer` to
write the two group schemes and their specialized map on the same
tests over the larger disc. The formula uses the image of \(d\) for
the ambient coordinates, by `AffineChart.ambient_spec`.

`HasTransfer.splitDiscExtension` starts with the pullback comparison
`HasTransfer.discExtension`. It changes the target realization using
`Local.splitExtension` and the preceding square. Thus it identifies
both groups and the transfer itself with those over the split arc
`Local.extendArc d`. This comparison is over the full disc and requires
no regularity at its closed point.
