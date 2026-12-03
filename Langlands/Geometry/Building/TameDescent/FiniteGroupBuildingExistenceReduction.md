# Proof of the reduction of the existence of the fixed-point map

`Langlands.Geometry.Building.finiteGroupBuildingExistenceReduction`
proves `FiniteGroupBuildingExistenceReductionStatement.{u}`. Given the
hypotheses of `FiniteGroupBuildingExistenceStatement`,
`ThetaFixedApartmentStatement` supplies \(h\), \(f\) and \(a\). These
give five of the seven fields of
`MaximalUnramified.IsFixedApartmentChart` for \(\varphi = j \gg c\):
`torus_comp`, `linear_comp`, `injective`, `normalizer_smul` and
`mem_fixed`. The supplied premise also says that the chart image
contains every point fixed by \(\Theta\) and by \(\varphi(S(K)^1)\).
The remaining two fields are proved below.
`IsFixedApartmentChart.exists_fixedPointEmbedding`
(`FixedPointApartmentGluing`) then gives the fixed-point map.

## Auxiliary results

- `IntegerValuationBuildingData.eq_of_isVertex_of_normalizer_fixed`:
  let \(x\) be a vertex of the apartment. A point \(z\) fixed by every
  normalizer element of the one-stabilizer of \(x\) equals \(x\). For
  each affine root \(\psi\) vanishing at \(x\),
  `exists_sharpFixer_normalizer_eq_affineReflection` gives a normalizer
  element of the sharp fixer of \(x\) acting as the reflection in the
  wall of \(\psi\). That element lies in the one-stabilizer
  (`sharpFixer_le_oneStabilizer`). So \(\psi(z) = -\psi(z)\), that is,
  \(\psi(z) = 0\). Since \(x\) is a vertex,
  `eq_of_isVertex_of_vanishingRoots_torsor` gives \(z = x\). This is the
  argument of `normalizer_fixes_vertex_of_isAlgebraicallyBounded` and of
  KP Corollary 7.4.8.
- `IntegerValuationBuildingData.map_mem_oneStabilizer_of_splitTorusUnit`: the bounded
  part of the maximal split torus lies in the one-stabilizer of every
  apartment point. It factors through the bounded part of the
  centralizer (`CentralizerDatum.comp_eq`,
  `IntegerValuation.map_mem_characterValuationKernel`), which lies
  there by `map_mem_oneStabilizer`.
- `MaximalUnramified.IsThetaBuildingAction.exists_fixed_of_isAlgebraicallyBounded`:
  let \(\Theta\) be finite, and let \(X\) be an algebraically bounded
  subgroup of \(H(K)\) whose elements commute with every \(\rho(t)\).
  Then some point is fixed by \(X\) and by every \(\rho(t)\). The proof
  uses the retraction distance (`retractionDistance`) and
  `exists_metric_of_retractionDistance`. They give a complete
  nonpositively curved metric for which \(H(K)\) acts by isometries and
  which is the root distance on the apartment. So every \(\rho(t)\) is
  an isometry (`IsThetaBuildingAction.isometry`). Sharp fixers are
  bounded, since they lie in one-stabilizers, which are bounded
  (`oneStabilizerBounded_of_centralizer_of_zeroRootFiltration`). Hence
  `exists_fixed_of_commonApartments` gives a point \(y_0\) fixed by
  \(X\). Its \(\Theta\)-orbit \(M\) is finite and nonempty, and every
  \(\rho(t)\) maps it onto itself. Each element of \(X\) fixes \(M\)
  pointwise, because it commutes with \(\rho(t)\) and fixes \(y_0\). The
  point given by `Metric.KP.boundedSetStabilizerFixedPoint` for \(M\) is
  fixed by every isometry preserving \(M\), hence by \(X\) and \(\Theta\).

## The two remaining fields

- `vertex_fixed`: let \(x\) be a vertex and \(K_x\) its one-stabilizer
  in \(G(K)\). Its image \(\varphi(K_x)\) is bounded
  (`IsAlgebraicallyBounded.image_rationalPointsMap`). Its elements
  commute with every \(\rho(t)\)
  (`IsThetaBuildingAction.map_smul_of_fixedPointRepresentation`). So
  some \(y\) is fixed by \(\varphi(K_x)\) and by \(\Theta\). Since
  \(S(K)^1 \subset K_x\), the premise gives \(y = h \cdot a(x')\). For a
  normalizer element \(n \in K_x\),
  \(h \cdot a(n \cdot x') = \varphi(n) \cdot y = y = h \cdot a(x')\), so
  \(n \cdot x' = x'\) by injectivity of the chart. The first auxiliary
  result gives \(x' = x\), so \(\varphi(K_x)\) fixes \(h \cdot a(x)\).
- `fixed_covered`: let \(y\) be \(\Theta\)-fixed.
  `ThetaFixedPointTorusStatement` gives \(g \in G(K)\) with
  \(\varphi(g s g^{-1})\) fixing \(y\) for \(s \in S(K)^1\). Then
  \(\varphi(g)^{-1} y\) is fixed by \(\Theta\) and by
  \(\varphi(S(K)^1)\). So it equals \(h \cdot a(x)\) for some \(x\), and
  \(y = \varphi(g) \cdot (h \cdot a(x))\).

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), proof of
Theorem 12.7.1, printed pp. 458–459 (PDF pp. 489–490), and
Corollary 7.4.8, printed p. 257 (PDF p. 288), for the vertex argument.
The fixed-point argument is the Bruhat–Tits fixed point theorem in the
form of KP Theorem 1.1.15(2), printed p. 6 (PDF p. 37), applied to a
finite orbit.
