# Splitting the cameral root condition in one frame

This is a local comparison for the use of the cameral description of the
regular centralizer in Ngô §§2.4 and 3.11. On an affine test over the twisted
characteristic base, choose a section of a torsor inducing the outer frame.
`Evaluation.IsRoot.chart` identifies the sections of any group scheme
realizing the twisted root condition with the split root group at the
parameter in that frame. `chart_naturality` compares restriction of sections
with the covariant map on root points for a change of affine test preserving
the chosen section.

The fixed group comparison `FixedChart.equiv` identifies families with
Weyl-equivariant points of a Weil restriction. To restrict it to root
subgroups, `mem_rootFamilies_iff_frame` reduces the geometric tests to
frames obtained from the chosen section. Every geometric point of the
split cameral cover gives such a frame by `FixedChart.existsFrame`, using
the isomorphism between the field and the global functions on its spectrum.
Applying a reflection to a frame precomposes the resulting ring map with
the reflection on the cover. Injectivity of the association in the fixed
section therefore identifies the two reflection tests. The matching formula
for the fixed group then identifies the two requirements that the root
value equal one. Restriction of the equivalence now uses the image and
injectivity clauses of `Evaluation.IsRoot`. Naturality follows from
restriction of evaluated families and naturality on the fixed groups.
