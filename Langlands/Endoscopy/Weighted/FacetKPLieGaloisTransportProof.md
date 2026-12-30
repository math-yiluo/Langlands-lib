# Galois transport of the Moy–Prasad Lie lattices

`Langlands.Endoscopy.Weighted.Facet.kpLieGaloisTransport` proves
[`KPLieGaloisTransportStatement`](FacetTameSplitFullLattice.md). For the
specified action on the reduced building and the constructed filtration,
\[
 Y\in\mathfrak g(l)_{z,r}\quad\Longleftrightarrow\quad
 \sigma Y\in\mathfrak g(l)_{\rho(\sigma)z,r}.
\]
The coefficient action on Lie vectors is
[`Lie.baseChangeGaloisEquiv`](../../GroupScheme/Lie/WeightSupportGalois.md).

## Proof and sources

The building action and depth conventions are from Kaletha and Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), Axiom 4.1.17, §9.2.1,
§§13.3.1 and 13.3.3 (pp. 470–471). This equivariance is derived from the
model comparisons in the Library. Validity supplies common apartments.
The proof uses the unramified apartment lift furnished for the parahoric
data, so it does not need the separate hypothesis of unramified descent
for every datum of the assignment.

Write \(z=p[x]\) and \(\rho(\sigma)[x]=q[y]\). The assumed adjoint
compatibility gives the translate formula by
[`map_adjoint_lieFiltrationOnBuilding`](../../Geometry/Building/KPLieFiltrationOnBuilding.md).
Projection to the Lie kernel of \(G\) via
[`Lie.kernelBaseChangeLinearEquiv_adjoint`](../../GroupScheme/Lie/BaseChange.md),
followed by [`adjoint_naturality`](../../GroupScheme/Lie/Adjoint.md),
shows that \(\sigma\) carries \(\operatorname{Ad}(p^{-1})Y\) to
\(\operatorname{Ad}(\sigma(p)^{-1})\sigma Y\). This reduces the comparison
to \([x]\) and \(q[y]\).

For \(n=\lceil-r\rceil_+\),
[`mem_lieFiltrationReal`](../../Geometry/Building/KPLieFiltrationDual.md)
tests the multiples by every element of \(\mathfrak m_l^n\) at depth
\(r+n\). The [nonnegative depth comparison](FacetGaloisDepth.md) applies
to each such multiple. The automorphism preserves the valuation ring
and maps the maximal ideal onto itself, hence permutes its \(n\)-th
power. Semilinearity therefore reindexes precisely the required tests,
and the adjoint action of \(q^{-1}\) commutes with their scalars.
