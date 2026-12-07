# Induction in stages for consecutive segments

The fine induction lists all occurrences of each block consecutively. Its
parameter at occurrence \(j\) in segment \(i\) is \(a_{ij}+t_i\).
`segmentInductionStages` identifies this induction with normalized induction
from the inner segment inductions at offsets \(a_{ij}\), twisted by the
determinant characters of exponents \(t_i\) on the segment blocks.

The construction matches the actual ordered fine and coarse matrix
coordinates. It composes four equivalences. The inverse of
`orderedRefinementInductionEquiv` passes from the fine induction to the
induction from the refined parabolic subgroup. `segmentInducingEquiv`
regroups the fine inducing representation as the tensor of the local
inducing representations of the segments; their exponents are still the
shifted ones \(a_{ij}+t_i\). Then `refinedInductionTensor` identifies the
result with normalized induction, from the segment Levi subgroup, of the
external tensor of the inner segment inductions at the shifted offsets
\(a_{ij}+t_i\). Finally `segmentOuterCenterShift` removes the shift from
the inner inductions: on segment \(i\), `inducedCenterShiftEquiv`
identifies the inner induction at offsets \(a_{ij}+t_i\) with the
twist by \(|\det|^{t_i}\) of the inner induction at offsets \(a_{ij}\),
and normalized induction of these block equivalences moves the shift
\(t_i\) to the outer segment block. The evaluation properties of
`orderedRefinementInductionEquiv`, `refinedInductionTensor` and the center
shift give the evaluation formula `segmentInductionStages_symm_eval` for
the composite. The offsets can be used in either order,
which gives the source and target comparisons for the within-segment
reversal of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §I.11.
