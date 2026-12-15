# Enveloping center criterion for KP trace smoothing

For a function on the automorphic quotient, `TraceCenterEigen` requires a smooth pullback to the cover on which each member of the adelic enveloping center acts by a scalar. The scalar may depend on the operator. In `traceCenterFinite_of_eigen` all central derivatives then belong to the span of the pullback itself, so the finite-dimensional span criterion gives center finiteness. This also applies to the zero function.

`traceSplitFinite_of_centerFinite` starts with smoothness and center finiteness. The image of the rational lift lies in the subgroup used to form the quotient. Hence the pullback is rationally left invariant. For each standard parabolic family, choose compatible radical lifts and apply `finite_splitTranslateSpan_of_centerFinite` to every maximal constant term.

Consequently `traceLevelSmoothing_of_centerFinite` deduces smoothing for a fixed discrete label from center finiteness of the pullbacks of all its `TraceSmooth` representatives for the given nonzero finite invariant measure. This is an application of the split finiteness criterion in `KPTraceSplitFinite`. It leaves the center condition on the label as a hypothesis.
