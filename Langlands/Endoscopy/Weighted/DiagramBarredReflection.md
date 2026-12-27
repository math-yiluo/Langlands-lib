# The ambient action on the neutral fixed torus

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.2,
pp. 147–148, identifies the connected centralizer with the barred
group by conjugation and uses the neutral fixed torus in the original
torus. The following construction supplies the reflection actions for
the folding calculation in the comparison of §5.3, p. 151.

`DiagramOriginalDirection.Barred.reflections` works with the connected
centralizer at the given integral position. It uses the original Borel,
the barred pinning, the Lie diagram and the identification of its map
`L.C.g` with the fixed torus map under the barred comparison. It assumes
that the twist preserves the original base and that an isomorphism from
the original pinning's root datum to `L.D.datum` realizes the specified
cocharacter coordinates. These coordinates send $y$ to `C.source y`
followed by the torus chart of the original Borel.

Over the separable closure, compose the map from the diagram's fixed
torus to its Levi torus with the conjugation `Q.pair.c` to the
reference torus and then with the chart. The resulting map $f$ lies
in a commutative square. On groups take the inclusion of the connected
centralizer followed by inner conjugation by the image in the ambient
group of the conjugating point of the diagram. Naturality of inner
conjugation, the two subgroup squares and the original Borel's torus
identity prove commutativity. The formula for `C.fixed` then identifies
$f_*$ with `L.C.g` in the two coordinate systems.

By `DiagramAmbient.regular_fixed` a cocharacter in this image pairs
nontrivially with every original root. The root comparison of the
original Borel makes its image generic in the pinned torus.
`DiagramReflectionLift.centralizer` shows that the centralizer of the
image of $f$ contains the centralizer of the maximal torus and lies in
that of the generic cocharacter. Both equal the maximal torus as
subgroup functors.
Applying [the normalizer construction](DiagramGeometricReflection.md)
now yields the lifts of all barred reflections. In particular, with
the signed centralizer root test, `DiagramReflectionLift.folding`
can be applied without further reflection data.
