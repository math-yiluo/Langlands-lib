# Ambient simple roots and the dimension of the derived cover

For an `MW.Frame` $A$, fix any geometric root datum `Q` on its torus.
`DescentAmbientPinStatement` first asks for a base preserved by `Q.σ`
and by the ordinary Galois action, using `Q.orbitOf` to read simple
indices as absolute roots. This is the action before any parameter
cocycle is applied. The geometric source of the base is the Borel
pair of the frame. Its Borel is twist stable and its geometric points
are Galois stable.

The second assertion holds for every base. Given an inner comparison
of the twist of a triplet $X$ with the same quasi-split chart, it reads
the Lie dimension `X.dimSC` as the number of absolute roots plus the
number of simple roots. The formula is the root count and coroot rank
of `GroupScheme.derivedLieDimensionCoroot`, transported across the
geometric inner comparison and the simply connected covering isogeny
in characteristic zero. The image of the base support is counted once
per simple root, before taking any orbits.
