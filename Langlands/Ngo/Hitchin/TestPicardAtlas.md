# Smooth atlases after specialization of the Picard stack

For the rigidification of Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §4.5.6 and Proposition 4.5.7, this module derives the atlas needed
to compare geometric components in §4.7. It assumes a
`RigidifiedRepresentation`, including smooth representability of framed
classes and uniqueness of framed arrows.

Let $X$ be the curve over $B$, let $a$ be a parameter over $A$, and fix
a mark $x:A\to X$ over $B$. For a smooth affine commutative coefficient
group $J$ over $C$ and a scheme $T\to A$, `RigidifiedRepresentation.testAtlas`
proves that the stack of torsors on $X_T$ under the specialization of $J$
has a smooth surjective scheme atlas locally of finite type over $T$.

The proof uses the base change of the rigidified representing group as
presenting scheme. It first pulls the universal framed object back to
tests over $T$. For $V\to T$, `parameterCurveIso` identifies the curve
formed directly over $V$ with the pullback to $V$ of the curve over $T$,
compatibly with the map to $C$. The two pullback projections prove
naturality. `MarkedTests.factorComparison` combines the comparison of
coefficient groups with transport along this isomorphism. Universality
therefore transfers to the model using the specialized group. Forgetting
the frame gives the desired presentation by `MarkedTests.presentation`.

For an algebraically closed field over $A$ and geometrically connected
marked group, `stackComponentsOfRepresentation` inserts this atlas in
`RigidifiedRepresentation.stackComponents`. The resulting equivalence
sends the component of a framed classifying point to the component of
its underlying torsor in the space of stack classes.

For the full line-twisted regular centralizer of a pinned form,
`ToralTwist.KostantPair.Centralizer.lineTestAtlas` uses smoothness and
affineness of that group. `lineStackComponentsOfRepresentation` applies
the comparison with the same rigidified representation, a regular mark,
a regular torus chart and the two surjectivity hypotheses for the chart
and the cameral map on the regular open. The chart gives the required
geometric connectedness at the mark through `lineStackComponents`.
