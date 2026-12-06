# Evaluation of global Harris CM de Rham forms in translated ball charts

`cmHarrisFullSectionAt` evaluates a degree-$q$ global section of the equivariant
de Rham complex at a ball point, a real frame and a finite adelic point.
`cmHarrisFullSectionSlice` fixes the transverse coordinates and extends the
result by zero off the ball. `contDiffOn_cmHarrisFullSectionSlice` proves that
this extension is smooth on the open ball by the local smoothness condition for
sections.

The transformation rules follow from `cmHarrisFullCover_actRel_iff` and the
labelled descent condition on a global section.
`cmHarrisFullSectionAt_translations` uses a label with trivial ball action, so
its derivative at a ball point is the identity. The rational factor gives the
coefficient action and the level factor gives the right translation of the
finite adelic coordinate.

`cmHarrisFullSectionAt_frame` changes the frame from $t$ to $t b$ for a real
similitude $b$ of positive multiplier. If $h$ is its norm-one factor, evaluation
at the origin in the new frame on the origin tangent frame agrees with
evaluation at $h\cdot o$ in the old frame on the tangent frame translated by
$h$. This uses `harrisBallFrame_mul` and the label with trivial rational and
level factors and positive component $b^{-1}$.
