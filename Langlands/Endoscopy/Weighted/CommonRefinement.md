# Common refined representatives at the surviving twists

In Waldspurger's *À propos du lemme fondamental pondéré tordu*, §5.4,
pp. 153–155, (3)–(6), the ordinary representatives belong to a smaller
Levi while the component count uses the larger neutral centralizer.
`CommonTwists.Refined` extends the toral shift at the chosen ordinary
point by a single projection. `exists_refined` obtains both from the
common twist family and the quasi-split hypothesis on `b₀`.

For each numbered twist, `neutral` composes the corrected embedding
with the rational Levi chart. By `corrected_range` and the group
identification of `DiagramSurvivingFamily`, the image is exactly
`family.classes.N i`. The commuting square in `DiagramIntegralTwist`
gives `neutral_factor`, which describes this same map through the
centralizer at the translated origin. `smaller` first uses the inclusion
of the standard face. It is injective by monicity of that inclusion,
the corrected embedding and injectivity of the chart. Its image is
contained in the larger neutral image.

`Refined.refinement` uses `Projection.refinementAt` with `smaller` as
its embedding and the original representative as base point. The
subgroup and Levi bounds follow from the preceding inclusions. The
ordinary class indices and the map from the covering group are the same
for all twists. `Index` and `point` thus require no twist argument.
`finite_index` uses the positive number of surviving twists to apply
finiteness of the refinement at one twist. `reps` identifies the class
upstairs by `Shift.stable_eq` and applies `Projection.cover_reps`.

`presentation`, `point_eq` and `shifted` relate these common coordinates
to the orbit points of each refinement and to the action of the inverse
transporter downstairs. These are identities of Lie points. Integral
comparison and transfer factors require further data.
