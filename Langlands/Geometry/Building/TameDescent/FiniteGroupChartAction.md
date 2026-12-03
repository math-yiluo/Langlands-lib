# Equivariance and isometry of a finite group action on the building

This module proves elementary consequences of
`MaximalUnramified.IsThetaBuildingAction F θ BH ρ`: each \(\rho(t)\) is
a chart isomorphism of the reduced building \(B(H)\) of \(H\) over
\(K = F^{\mathrm{ur}}\) along the automorphism \(\theta(t)\) of \(H(K)\).
That is, there are \(c \in H(K)\) and an affine automorphism \(e\) of the
apartment carrying affine roots onto affine roots with
\(\rho(t)(g \cdot x) = \theta(t)(g)\,c \cdot e(x)\) for \(g \in H(K)\) and
apartment points \(x\).

## Results

- `IsThetaBuildingAction.map_smul`:
  \(\rho(t)(g \cdot y) = \theta(t)(g) \cdot \rho(t)(y)\) for every
  \(g \in H(K)\) and every point \(y\) of \(B(H)\). Write
  \(y = k \cdot x\) with \(x\) in the apartment
  (`exists_smul_apartmentMap`), apply the chart formula
  (`IsChartIso.map_smul_apartmentMap`) to \(gk\) and to \(k\), and use
  that \(\theta(t)\) is multiplicative.
- `IsThetaBuildingAction.map_smul_of_fixedPointRepresentation`: let
  \(c : C \to H\) satisfy `IsFixedPointRepresentation θ c`, so its points
  are the \(\Theta\)-fixed points of \(H\), and let \(j : G \to C\) be a
  homomorphism. Then every \(\rho(t)\) commutes with the action of each
  \((j \gg c)(g)\), \(g \in G(K)\). The point \((j \gg c)(g)\) factors
  through \(c\), so it is fixed by \(\theta(t)\), and `map_smul`
  applies.
- `IsThetaBuildingAction.rootDistance_eq_of_transportedRoots_eq`: an
  affine automorphism \(e\) of the apartment that carries the affine
  roots onto themselves preserves the Euclidean root distance
  `KPApartmentData.rootDistance`,
  \(d(x, y) = \bigl(\sum_\alpha \alpha(x - y)^2\bigr)^{1/2}\) over the
  relative roots \(\alpha\) of the maximal split torus. By
  `unramifiedAffineRootDerivatives` the derivatives of the affine roots
  are exactly the relative-root forms, which are injective in
  \(\alpha\) (`SpecialCompact.rootForm_injective_of_split`). The dual of
  the linear part of \(e\) carries the set of derivatives onto itself
  (`AffineRootSystem.derivativeRoots_transportedRoots`). It therefore
  permutes the relative roots, and reindexing the finite sum gives the
  equality.
- `IsThetaBuildingAction.isometry`: for every metric on \(B(H)\) for
  which \(H(K)\) acts by isometries and whose restriction to the
  apartment is the root distance, each \(\rho(t)\) is an isometry. Put
  two points in a common translated apartment \(g \cdot A\)
  (`commonApartments`). The chart formula writes their images as
  \(\theta(t)(g)c\) times the images of \(e(a)\) and \(e(b)\). The
  previous lemma and the invariance of the metric then give equal
  distances. `exists_metric_of_retractionDistance` in
  `IntegerValuationBuildingMetricReduction` provides a complete
  nonpositively curved metric with these two properties from a
  retraction distance.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Chapter 12
considers a finite group \(\Theta\) of automorphisms of \(H\) acting on
the building (§12.1 and Theorem 12.7.1, printed pp. 436–437 and 458,
PDF pp. 467–468 and 489). Remark 12.7.2 (printed p. 459, PDF p. 490)
uses the \(G(K)\)-invariant metric on the fixed points that is
Euclidean on apartments. The lemmas here are derived: equivariance
follows directly from the chart formula, and the isometry statement
from the fact that the root distance depends only on the relative
roots, which the affine automorphism permutes.
