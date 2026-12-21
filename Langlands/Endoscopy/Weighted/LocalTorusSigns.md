# Root signs and rational parabolics on the common torus

For the rational parabolics of Halleck-Dubé, *The weighted fundamental
lemma for non-split groups*, arXiv:2611.26750v1, §16.1, p. 150, one needs
to distinguish the embedded Levi from its conjugacy class. This module
derives the following tests in the coordinates of `LocalTorusDirections`.

* Inclusion of zero-root sets implies inclusion of dynamic centralizers.
* Inclusion of dynamic parabolics is equivalent to inclusion of the
  nonnegative-root sets, or to **reverse** inclusion of the positive
  relative root sets.
* The centralizer is represented by the given Levi inclusion precisely
  when the zero-root set is its prescribed index set $S$.

For the first two tests, the dynamic subgroups are representable by
`Dynamic.rationalParabolicModel`, so faithfully flat base change to the
separable closure reflects the inclusions. There the torus is split and
maximal. The tests follow from `dynamicCentralizer_le_of_root_zero_imp`
and `relativeRootSignInclusions` by the computation `ambient_roots`.
The sign reversal uses the opposite root, obtained by reflecting a root
in itself, and `Direction.mem_positive` for the restricted root.

To prove the last test, `chart_direction` starts with a rational
parabolic chart. The dynamic description of parabolics and the central
cocharacter theorem for the original Levi give a cocharacter central in
that Levi. It factors through the common maximal torus. The centralizer
is the embedded Levi by `IsRationalLeviSubgroup.centralizer_eq_of_dynamicParabolic`.
Thus `zeros_of_centralizer` identifies the zero set for this direction
and yields `invariantCut`. Every other direction with the same zeros
has the same centralizer by the first test in both orders. Finally,
`exists_chart` uses `fixedLeviParabolicModel` and completeness of the
rational charts to recover a chart for each such direction.
