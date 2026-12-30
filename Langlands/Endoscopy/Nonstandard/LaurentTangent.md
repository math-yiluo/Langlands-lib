# The differential in a pinned geometric frame

Let $G$ be the generic group of an integral model $A$ over the ring of
integers of $F$. Write $K=F^{\mathrm{sep}}$. Suppose the integral group is
identified with a twist of a group $H$ over a coefficient field $k$.
A geometric frame of the torsor and the isomorphisms of the model give an
isomorphism $H_K\simeq G_K$, denoted by `framedIso`. The coefficient
algebra on $K$ is required to give the same base map as the composite
through the integral model.

`genericPoint_frame` compares two points of the integral Lie scheme over
$K$. One is obtained by viewing a rational tangent $x$ as a Lie section
and restricting the corresponding `genericPoint` to $K$. The other comes
from a tangent $y$ of $H_K$ via the split Lie chart and the differential
of the model identification. The hypothesis says that the differential
of `framedIso` sends $y$ to the extension of $x$.

The proof evaluates both points on $\operatorname{Spec} K[\epsilon]$ with
$\epsilon^2=0$. This detects equality because `affineThickeningMap` is an
isomorphism and the points of a relative Lie scheme correspond bijectively
to elements of the identity kernel.

* `genericPoint_value` uses the restriction formula for `lieSectionEquiv`
  and the defining equations for the differential and Lie pullback. It
  recovers the dual-number point of $x$ followed by the inverse generic
  identification and projection to the integral group.
* `split_value` evaluates the split Lie chart using `affineLieChart_spec`.
  In `frame_value`, the projection of the thickening pulls the frame back
  to the frame used in the group chart. Naturality identifies the two
  chart computations. Equality on the pullback group follows by checking
  its two projections.
* `framedIso_projection` projects the tower isomorphisms and cancels the
  two generic identifications. The equation for the differential on the
  integral group now identifies the two dual-number points.
