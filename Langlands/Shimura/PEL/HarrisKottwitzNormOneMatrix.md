# The topological group chart for the Harris norm-one slice

Let \(G^1\) be the actual real slice defined by \(\nu^2=1\), where \(\nu\) is
the similitude multiplier. Assume \(3\le n\) or that there is a real place
other than the distinguished one. The multiplier is positive in this range,
so \(G^1=\ker\nu\). In the signature matrix chart this kernel is the product
of \(U(n-1,1)\) at the distinguished place and \(U(n)\) at the other real
places.

`harrisNormOneMatrixChart` is the continuous multiplicative equivalence
underlying `HarrisNormOneMatrixChartStatement`. Its forward map takes the
units coordinate of `harrisRealChartHomeomorph`. Its inverse applies the
inverse real chart to a unitary element with multiplier \(1\). These
descriptions prove continuity in the inherited topologies. The
`harrisNormOneMatrixChart_compact` equality follows from the defining
stabilizer chart. It identifies the image of `harrisNormOneCompactHom` with
the inclusion of the matrix compact subgroup into the signature unitary
group.

This is a restriction of the real signature product in Section 1 of
Kottwitz's *On the \(\lambda\)-adic representations associated to some simple
Shimura varieties*, printed pp. 654–655 (PDF pp. 2–3). The continuous
equivalence and the compact comparison use the matrix chart and the
multiplier-one and stabilizer inclusions.
