# Geometric transport onto the whole target Levi

Let the Weyl representative conjugate the Levi of the flattened source
refinement onto the target Levi. `wholeLeviGeometricPieceEquiv` identifies
the geometric piece of a smooth inducing representation with its normalized
refined source Jacquet module on the flattened Levi, transported by inverse
Weyl conjugation.

`flattenedLeviEquiv` identifies the flattened source coordinates with the
refined subgroup of the source Levi. The equality between this subgroup
and the source intersection identifies the first two source actions by
`subgroupEqualityCompEquiv`. The compatibility of the flattened coordinates
with the ambient matrix embedding lets `intersectionTransportEquivOf`
identify the transported intersection action with the restriction of the
transported action on the full target Levi. `subgroupEqualityEquiv` rewrites
that restriction using the target refinement equality.

`targetLevi_eq_top_of_flattened_conjugates` gives that the target refined Levi
is the entire target Levi. The transported action is smooth by
`isSmooth_transport`, so `fullRefinedInductionEquiv` evaluates the normalized
refined induction to this action. This gives the whole-target-Levi case of the
geometric piece in Bernstein–Zelevinsky (1977), §2.12, p. 448.
