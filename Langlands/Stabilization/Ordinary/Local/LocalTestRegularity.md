# Smoothness of local tests in the ordinary Lie group topology

`LocalTestRegularityStatement` concerns the local tests in
`Langlands.Endoscopy.Global.LocalTests` at the places of a number field.
Every test is continuous on each component. At each infinite place each
component admits a finite dimensional real Lie group atlas on its given
topological group of points. The same atlas works for all choices of
subgroup $K$. Membership in `LocalTestData.smooth` is equivalent to
smoothness for that atlas together with finite dimensional span of the
two-sided $K$-translates. This equivalence concerns the smoothness condition
alone. Central equivariance and compact support modulo the centre remain
separate requirements on tests.

This is an internal step toward detecting germs by regular classes as in
Arthur, *A stable trace formula III*, §3, pp. 31 and 36–38. Continuity enters
the domination of translates in `OrbitalTranslateBoundStatement`. The
archimedean criterion permits smooth averaging on the actual point group.
It comes from the coordinate criterion for the real atlas of a smooth
affine group, applied over the completion, and from the real linearity of
the specified embedding of that completion into $\mathbb C$.
