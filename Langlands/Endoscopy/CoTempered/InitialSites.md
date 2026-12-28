# Simultaneous selection of supercuspidal factors

`InitialSitesStatement` supplies the detection condition of `InitialProjection` for a finite family of GL coordinates. The intended application is the Jacquet module for the ordered word used in the standard module reconstruction of AGIKMS, arXiv:2410.13504v3, Lemma 7.2.2(2), printed pp. 122–124. This finite intersection argument is a derived step.

Assume `StarCuspidalSliceStatement` and `StarProductQuotientStatement`. Let $M$ be a Hausdorff locally compact totally disconnected topological group, $E$ a field with local field data, and $X$ a finite-length admissible smooth complex representation of $M$.

An `InitialSites.Site` consists of a continuous group isomorphism $M\simeq\mathrm{GL}_n(E)\times H$ with continuous inverse, a local group $H$, a positive rank $n$ and an irreducible supercuspidal representation $\rho$ of this GL factor. `Site.keeps` holds for a simple class if a representative restricts along the first factor with $\rho$ as a subquotient. Use any finite family of such data for $M$ over the same field. No compatibility between the charts is required.

If a subrepresentation of $X$ has an irreducible subquotient passing every test, it has an irreducible quotient passing every test. This is `InitialProjection.Detects` for the conjunction of the tests. The quotient can change the residual factor. The family may be empty. The assertion applies to repetitions and makes no claim of semisimplicity for the module being projected.
