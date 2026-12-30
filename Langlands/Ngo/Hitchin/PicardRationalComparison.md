# Comparing rationally framed Picard torsors

Work over an algebraically closed field on a smooth separated integral
curve with Noetherian underlying space. Evaluate the family over this
field, choose disc coordinates at all points and fix a parameter \(a\).
Use a commutative group scheme \(J\) over the parameter space, affine,
flat and locally of finite presentation. Fix a group scheme \(G\) over
the curve, its action on \(V\), an invariant map \(\chi\) to the parameter
space, a Higgs object over \(a\) and a stabilizer evaluation for \(J\).

For a finite set \(s\) of closed marks, take reference sections at the
discs and an open of \(V\). For any Picard torsor with a frame away
from \(s\), `rationalLabels_frameLoops` computes the labels of the
generic frame by extending the loop tuple by the identity. This follows
from `rationalLabels_open` and the component computation `frameLoops_apply`.

In particular any loop tuple \(z\) at the marks is realized by the glued
torsor with the frame `loopRationalFrame`. Apply `frameLoopsEquiv` to
the identity comparison on the glued torsor and restrict the resulting
open section to the generic point. The defining property of the
equivalence gives the tuple \(z\), so `rationalLabels_loopRationalFrame`
gives its extension by the identity on the whole curve.

Suppose also that \(G\) is smooth and affine. Then `rationalLabels_eq_iff`
states that two rational frames have equal labels precisely when an
isomorphism of their Picard torsors carries one to the other. Spread
both frames out, shrinking the first open to the second. Take geometric
reference sections there and use the whole of \(V\) as the open. By
injectivity of extension, label equality reduces to equality of the two
loop tuples. Now `frameLoops_eq_iff` gives the desired criterion for the
open frames. For each proposed isomorphism, the equality of sections can
be tested at the generic point by `genericAway_ext`, using affineness
of the target torsor.
