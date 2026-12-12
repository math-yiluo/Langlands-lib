# Regular comparisons for common-multiplier charts

`SimilitudeChartDatum` has a cyclic unramified étale scalar algebra \(E_0/F_0\)
and a family of relative similitude data over \(F_i\). The three chart comparison
statements use a finite nonempty index type for this family. The equivariant
tensor coordinates identify \(F_i\otimes_{F_0}E_0\) with the scalar extension
algebra of each factor. They include the split quadratic algebra, with the
exchange action. The ordinary and extension point groups \(P_0,P_E\) are the
products of the actual relative groups. For their multiplier maps \(\nu\),
write \(B_j=\nu(P_j)\). The constraint `common` uses the image \(C_j\) of the
common scalar group, and `one` uses the trivial subgroup. The chart group is
\(J_j=\nu^{-1}(C_j)\), and \(Q_j=B_j\cap C_j\) is its multiplier image.

| Chart object | Ambient object | Comparison statement |
| --- | --- | --- |
| \(J_0,J_E\) and their hyperspecial levels | The products \(P_0,P_E\) and their product levels | `map_J₀`, `map_Jₑ`; `chartLevel₀`, `chartLevelₑ` |
| Regular stable classes and the twisted norm fibre in \(J_0,J_E\) | The relative classes and norm conditions in each factor | `ChartNormFibreComparison` |
| Spherical functions and Satake evaluation on the chart tori | Spherical extensions, product radical integrals and the product torus norm | `ChartSatakeComparison` |
| Chart centralizer Haar and orbital integrals of chart tests | The regular centralizers and orbital integrals of the extended tests | `ChartQuotientMeasureComparison` |

`ChartNormFibreComparison` requires the scalar condition
\(\nu(\gamma)\in N Q_E\) along with nonemptiness of the ambient relative norm
fibre. Its scalar Hilbert 90 identity concerns the kernel of the norm on
\(B_E\). Consequently the comparison asks for adjustment of each ambient
twisted class to any specified multiplier in \(Q_E\) above \(\nu(\gamma)\).
With the convention \(g^{-1}\delta\sigma(g)\), the multiplier changes by
\(\sigma(\nu(g))/\nu(g)\). In an ambient ordinary class the chart classes are
indexed by \(B_0/(\nu(T_1)Q_0)\), with \(T_1\) the ordinary centralizer. In an
ambient twisted class meeting the chart they are indexed by
\(B_{E,\sigma}/(\nu(T_\sigma)Q_E)\), where \(B_{E,\sigma}\) consists of the
multipliers with coboundary in \(Q_E\). `ChartClassIndexing` specifies these
quotients by eligibility and equality of the indices of conjugators. The
comparison also states finiteness of both regular chart fibres and identifies
their centralizers with intersections of the ambient centralizers.

`ChartSatakeComparison` specifies restriction of ambient double cosets,
spherical extension of chart functions, and Cartan representatives on the
chart tori. The multiplier constraints on the diagonal valuation coordinates
are the images of \(C_j\) under the local valuation maps. For the multiplier-one
chart these are zero. The chart coefficient uses the product radical Haar and
the product of the relative square-root modulus weights, and integration over
the chart torus uses its Haar measure with the chart torus level of volume one.
The comparison equates the coefficients on these lattices, states the vanishing
outside them, and compares `IsChartNormPair` with `IsProductNormPair` via the
relative torus norms. On a common scalar with constant valuation \(k\) in the
extension coordinates, the scalar norm has valuation \([E_0:F_0]k\), with the
degree interpreted as the cyclic degree for an étale algebra. The ordinary chart
test in a norm pair vanishes at regular points outside the scalar norm image.

`ChartOrbitalDisintegration` specifies compatible quotient measures over
\(\nu(T_j)\backslash B_j/Q_j\). The fibre represented by \(g\) is the left
quotient of \(J_j\) by the conjugated centralizer intersected with \(J_j\), and
its map to the ambient orbital quotient is \([h]\mapsto [gh]\). The scalar Haar
gives the image of the product level volume one, and the centralizer image Haar
gives its intersection with that image volume one. `ChartOrbitalClassSum`
states that the pieces indexed by chart classes have mass one and give the
ordinary or twisted orbital sum, including integrability. The comparison
identifies the ordinary unit multipliers in the centralizer image and the
twisted support in \(B_{E,\sigma}\nu(K_E)\). For associated points the two
centralizer multiplier images and their intersections with \(Q_j\) correspond
under scalar extension. `ChartAssociatedCentralizerMeasures` uses this
identification to compare the induced chart centralizer Haar measures.

The scalar quotient and orbital comparison are derived from Kottwitz,
*Base change for unit elements of Hecke algebras*, §4, printed pp. 249–250,
where the central extension and the quotient integral are compared.
[Kottwitz 1986](https://www.numdam.org/item/CM_1986__60_2_237_0/)

The Hecke inclusion, Satake restriction, stable classes and measure
calibration follow the comparison in Clozel, *The fundamental lemma for
stable base change*, §6.1, printed pp. 282–285, especially §6.1(b)–(c).
The multiplier quotients and valuation conditions above express that
comparison in the relative similitude coordinates.
[Clozel 1990](https://doi.org/10.1215/S0012-7094-90-06112-5)
