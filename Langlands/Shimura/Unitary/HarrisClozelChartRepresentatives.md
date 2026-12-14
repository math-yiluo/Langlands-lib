# Stable representatives in an unramified unitary chart

This is a consequence of the two regular conjugacy criteria in
`UnitaryChartConjugacy`. It connects the exact fibres of
`HarrisClozelAbstractStableMatching` with the sets used for the spherical
fundamental lemma. Write $j$ for the chart inclusion, $θ$ for the chart
twist and $a=j(γ)$ for a regular semisimple unitary point in the chart.

`mem_chartStableSet_iff` identifies the ordinary stable set with the
geometric stable class by inverting the conjugator. Thus
`chartStableRepresentatives` preserves the count and all representative
points.

For `chartNormRepresentatives` assume $θ^2=1$. Every representative of the
exact fibre has norm $a$ and so lies over the stable class. Conversely, if
$δθ(δ)=hah^{-1}$, the twisted conjugate $y=h^{-1}δθ(h)$ satisfies
$yθ(y)=a$. A representative covering $y$ therefore covers $δ$ as well.
Distinctness is unchanged, since twisted conjugacy is tested in the same
ambient group. This proves that the same list also represents the larger
set, without requiring equality of the two sets.
