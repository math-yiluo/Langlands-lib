# Restricting the analytic coefficient lift to a chart domain

Fix an isometric embedding of complete ultrametric fields \(e:K\to L\)
and a compatible \(K\)-analytic atlas. Choose a chart in the saturation of
its extension to \(L\) and a finite rational cover of the chart's chosen
local-domain representative. The corresponding chart-domain presentation
has the represented full-domain algebra on its greatest chart. Its
inclusion goes into the extended atlas before saturation.

For an isometric coefficient automorphism \(\tau\) fixing the image of
\(K\), suppose \(\tau^{-1}\) belongs to the cover's section subgroup.
The inverse automorphism supplies the second field embedding in a tower
whose direct embedding is \(e\). It makes the same chart domain admissible
as source and target for the tower restriction. The two parent charts
coincide, so the restricted compatible strong map commutes with the
inclusions into the tower. Localization preserves that square. The equality
of the composite field embedding with \(e\) transports the localized
tower comparison to the map component of the analytic lift of \(\tau\).

The restricted map takes the greatest source chart into the greatest
target chart. Its bounded pullback there, precomposed with the scalar
embedding for \(\tau^{-1}\), gives
`coefficientChartDomainSectionPullback` on the full represented section
algebra. The tower pullback formula identifies this map with
`coefficientDomainSectionPullback` for the cover element represented by
\(\tau^{-1}\).

Suppose a topological group \(G\) acts on the coefficients through
\(\rho\) and evaluation at each coefficient is continuous. The finite
cover gives an open subgroup of \(G\) whose elements have images in the
cover's section subgroup. For \(g\) in this open subgroup, the full chart
pullback of the analytic lift of \(\rho(g)^{-1}\) is the bounded operator
`openDomainSectionMap` at \(g\). The double inverse in the formula is
the result of using a left analytic action and pulling back sections.

The construction uses the ground-field extension maps of V. G. Berkovich,
*Étale cohomology for non-Archimedean analytic spaces*, Publ. Math. IHÉS 78
(1993), §1.4, printed p. 30 (PDF p. 27). The coefficient action and its
restriction to represented domains give the operators used in the
continuity tests of Berkovich, *Étale equivariant sheaves on p-adic analytic
spaces*, unfinished 1995–1996 manuscript, §1.1 and Example 1.1.1(i),
printed/PDF pp. 1–2.
