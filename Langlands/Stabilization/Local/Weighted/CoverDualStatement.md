# The two maps on geometric distributions

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.3.1, p. 346, transpose the two test maps of p. 344 after
the regular orbital integral comparison on pp. 344–345.
`CoverDualLaws` treats the resulting maps on geometric distributions.

For a rational chart \(X\), `geomIn X V` consists of linear forms on
the ambient orbital quotient carried by a set \(O\subset V\) contained
in finitely many rational conjugacy classes. Being carried by \(O\)
means vanishing on classes of tests zero on \(O\). `ambient` includes
this space into `sourceGeom X`. In addition to the regular comparisons
of `RegularPassage`, the statement assumes `HasCuts` on both open
sets. Each such \(O\) can therefore be enclosed in a clopen union of
orbits inside the open set. For a clopen invariant neighborhood the
neighborhood itself gives the cut.

The first map takes geometric distributions on \(V^\star\) to geometric
distributions carried in \(q(V^\star)\). Its value on the class of a
compact test \(f\) in \(V\) is the original form evaluated on the
class of its star average, with coefficients \(\omega(u)/|U|\).
The same map works for every choice of representatives modulo the
full image \(q(G^\flat(F))\).

The second takes geometric distributions on \(V\) to geometric
distributions on \(V^\star\). For a compact star test \(\varphi\),
evaluate the almost compact extension of the original distribution
on the class of \(f\) with \(f(zq(x))=\varphi(x)\) inside the chart
and zero outside. The extension of the distribution uses the height
slices of II.1.6, pp. 197–198, as in `SourceExtensionLaws`.
Both linear maps are uniquely determined by these pairings. The
description of the isotypic projection on p. 346 is a further assertion.
