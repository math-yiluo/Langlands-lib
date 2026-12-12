# Smooth test functions in \(L^2\)

`RealReductiveGroup.smoothTestToL2` sends a compactly supported smooth
function on \(G\) to its \(L^2(G,\mu)\) class. Finiteness of \(\mu\) on
compact sets gives square integrability. When every nonempty open set has
positive measure, almost-everywhere equality of continuous functions gives
pointwise equality, so the map is injective.

For a regular Borel measure, `denseRange_smoothTestToL2` gives density of
the image. The proof first approximates an \(L^2\) class by a continuous
compactly supported function. Smooth approximation in the exponential
charts controls the uniform error and keeps the support in the original
support. On this compact set, the \(L^2\) error is bounded by the uniform
error times the square root of the measure. Choosing the uniform error
with this factor gives the desired approximation.
