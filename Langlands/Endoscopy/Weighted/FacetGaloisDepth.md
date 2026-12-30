# Transport at nonnegative depth

Let \(G/F\) be affine, \(l/F\) a finite extension of nonarchimedean local
fields with compatible valuations, and \(P\) parahoric building data for
\(H=G_l\) satisfying the apartment axioms and having common apartments.
Let \(\Phi\) be a building isomorphism semilinear for
\(\sigma\in\operatorname{Aut}_F(l)\). For apartment points with
\(\Phi[x]=q[y]\), `GaloisTransport.apartment_depth` gives
\[
 X\in\mathfrak h_{x,r}\quad\Longleftrightarrow\quad
 \operatorname{Ad}(q^{-1})\sigma X\in\mathfrak h_{y,r}
 \qquad(r\geq 0).
\]

## Proof and sources

The lattices are those of Kaletha and Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), §§13.3.1 and 13.3.3, pp. 470–471. By
[`moyPrasadLieSpan`](../../Geometry/Building/KPMoyPrasadLieSpanProof.md)
these apartment lattices equal the Lie lattices of the depth models.
[`baseChangeMap_mem_moyPrasadDepthLie_inLift_iff`](../../Geometry/Building/KPMoyPrasadProductLift.md)
tests membership after extension to the maximal unramified field \(K\),
at the points of the chosen apartment lift \(A\).

[Lifting the coefficients](FacetGaloisCoefficients.md) and
[comparing the towers](FacetGaloisTower.md) give the upper group
isomorphism and its formulas on points and Lie vectors. The order on
\(K^\times\) is preserved by the valuation formula.
[`exists_chartIso_of_fieldIso`](../../Geometry/Building/TameDescent/IntegerFieldBuildingComparison.md)
gives the upper chart isomorphism \(E\). By
[`intertwines_lift`](FacetGaloisLift.md), its value at \(A[x]\) is
\(q A[y]\), using the extension of \(q\) to \(K\).
Hence translation by the extension of \(q^{-1}\) brings this point to
\(A[y]\). Apply
[`map_depth_of_translated_chartIso`](../../Geometry/Building/UnramifiedDepth/Finite/ChartTranslation.md)
with exactly this translation. The extra differential is the extension
of the adjoint action by `GenericLie.map_innerIso`,
`GenericLie.baseChangeMap_target` and `baseChange_innerIso_hom`.
