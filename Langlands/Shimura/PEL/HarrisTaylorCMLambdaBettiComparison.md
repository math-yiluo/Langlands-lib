# Comparison of λ-adic and Betti cohomology on the Harris CM tower

`cmHarrisLambdaBettiComparison` proves `CMHarrisLambdaBettiComparisonStatement`
in the namespace `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`. Fix a level
\(U\), a coefficient representation on \(W\) over \(K\), and the tower data
of the statement. Assume that \(A\) is a division algebra and that the tower
has the given complex uniformization \(u\) with index set \(I\). For each
prime \(\ell\), place \(\lambda\mid\ell\) of \(K\), and degree \(i\),
with the indicated derived categories, the theorem gives the existence of a
\(K_\lambda\)-linear equivalence
\[
 H^i(S_U\times_F\bar F,W)_\lambda \simeq
 K_\lambda\otimes_K \bigl(I\to H^i(\mathrm{Sh}_U(\mathbf C),\mathcal W)\bigr).
\]
Here the left side is the underlying vector space of `cmHarrisLambdaCohomology`.
The right side uses `cmHarrisBettiCohomology`, the sheaf cohomology of
`cmHarrisLocalSystem`, with one copy for each index of the uniformization.

## Proof

The Lean proof applies `cmHarrisLambdaBettiComparison_of_artin` from
`HarrisTaylorCMLambdaBettiFromInputs` to
`Langlands.Cohomology.ArtinComparison.artinCohomologyComparison`. The
naturality of this last theorem in finite locally constant coefficients is
essential. After proper base change along the embedding supplied by \(u\),
`cmHarrisGeometricToTopologicalTorsionCohomologyIso` uses that naturality to
compare the entire diagrams of cohomology groups, including the reduction maps.

The reduction uses the open stars of a finite triangulation of the complex
level. On contractible intersections, the uniformization identifies the
analytic torsion coefficients with reductions of the transported Betti lattice.
`cmHarrisIntegralCochainReductionIso` realizes the resulting Čech complexes as
reductions of a single integral complex. Its terms are finitely generated, so
`harrisCoefficientCochainReductionLimitIso` identifies the inverse limit of
the cohomology of the reductions with the cohomology of the integral complex.

Finally `cmHarrisVertexStarScalarCochainIso` identifies the integral and Betti
complexes after scalar extension to \(K_\lambda\). Flatness lets both scalar
extensions commute with cohomology. `cmHarrisLambdaBettiOfFiniteCochains`
combines these identifications to give the displayed equivalence.

## Sources

The finite-coefficient comparison is SGA 4, Tome 3, Exposé XI, Théorème
4.4(iii), pp. 74–75. Harris and Taylor, *The Geometry and Cohomology of Some
Simple Shimura Varieties*, §III.2, pp. 94–95, describe the lattice coefficient
systems. Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties* (1992), p. 655, relates the corresponding Betti and λ-adic
sheaves. The vertex-star Čech argument is the Library's implementation of the
passage from finite coefficients to this comparison.
