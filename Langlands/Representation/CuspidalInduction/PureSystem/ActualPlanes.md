# Incident planes in the reduced building

For `h : ChartData D`, the geometry of
[DepthGrids](../DepthGrids.lean#L96) with the metric supplied by `h`
satisfies [PlaneFacts](Planes.md). The old grid uses the cut list
$0,b,\ldots$. The lower grid uses $0,s,b,\ldots$.

`Frame.open_levi` uses [`Frame.levi_eq`](../FrameReach.lean#L28) at the
base point. Both Levi groups are intersections with the same translated
middle group. Inside the second Levi, membership in the first amounts
to membership in the open strict group at the first depth. For decreasing
depth the actual inclusion is [`Frame.nested`](../FramePassage.lean#L31).

`Frame.refined_model` follows [ActualPassage](../ActualPassage.lean#L28)
for arbitrary nested lists of cuts. Lift the incident point to the
closed old facet using `cell_closure`. Choose a general vector for the
refined facet there. Its affine span lies in the old plane by
[`Frame.refined_plane`](../FramePlanes.lean#L59). The inclusion gives
`Inside.inner` in [FrameInside](../FrameInside.lean#L54) and `Inside.test`
in [FrameStages](../FrameStages.lean#L32). Applying
[`AtPoint.staged`](../GroupFlags.lean#L68) gives the compatibility at
every point required by `Subflat`.

Finally `planeFacts` opens the offered model to recover its frame. The
first two fields follow from [`Frame.closed_inside`](../FrameRay.lean#L27)
and [`Frame.full_through`](../FramePlanes.lean#L35), using constancy of
grade on the old cell. The last two use `refined_model` at the respective
depths. The frame defining the lower model is the original one, so the
plane and both radicals are unchanged.
