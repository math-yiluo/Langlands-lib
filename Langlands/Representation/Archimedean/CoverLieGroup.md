# Lie group charts on a finite central cover

Let \(p:\widetilde G\to G\) be a finite central cover of a real reductive
group with ambient Lie algebra \(\mathfrak g_{\mathbb R}\).
`RealReductiveGroup.coverChartedSpace` lifts the exponential charts of \(G\)
along the local homeomorphism \(p\). The smoothness criterion for maps into
the lifted atlas applies to multiplication and inversion because \(p\) is
a homomorphism. This gives `lieGroup_cover`, and the same charts make \(p\)
smooth.

The chart at \(\tilde g\) is the chart at \(p(\tilde g)\) composed with \(p\).
The chain rule at the identity therefore gives
`mfderiv_coverProjection_one`, since each chart has identity derivative at
its basepoint in the tangent-space model. The tangent map preserves the
bracket by `groupHomTangent_lie_of_separating`, using smooth scalar functions
on the finite-dimensional base to separate its tangent vectors. Composing
the inverse tangent map with `expChartLieEquiv` yields `coverLieEquiv`.
The lifted exponential line projects to the original exponential line,
so its initial velocity in the lifted chart is the given Lie algebra
element.

For a minimal parabolic pair, `finite_connectedComponents_cover` uses
`coverKANHomeomorph`. In those coordinates, scaling the split and nilpotent
coordinates to zero joins every element to its compact coordinate. Thus the
compact preimage of \(K\) surjects continuously onto the space of connected
components. That space is discrete by local connectedness of the atlas
and compact by the surjection, hence finite.
