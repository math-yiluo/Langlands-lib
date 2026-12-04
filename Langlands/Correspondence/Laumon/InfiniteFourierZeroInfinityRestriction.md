# Restriction of the nearby stalk at \(\infty'\) to the point \((0,\infty')\)

In the proof of Laumon 1987, (2.5.5), printed p. 168, the stationary
phase (2.3.3.1)(iii), p. 161, writes the generic monodromy at
\(\infty'\) of the transform of \(j_!F[1]\) as a direct sum over the
points of \(D - \mathbb G_m = \{0,\infty\}\). For \(F\) tame at \(\infty\)
the summand at \(\infty\) vanishes, so the generic monodromy is the
summand at \((0,\infty')\). This module proves the Lean form of that
step: the restriction to the stalk at \((0,\infty')\) is an isomorphism
in degree \(-1\).
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

## Declarations

Throughout, \(k\) is a finite field, \(\ell\) a prime different from its
characteristic, \(\psi\) an additive character and \(K\) a bounded
constructible complex on \(A\). The singular points of \(\mathbb G_m\)
are the elements of `infiniteFourierSingularPoints k (gmOpen k)`: the
geometric points of the special fibre \(D \times \bar s\) of the chart at
\(\infty'\) over \(\bar s\) and outside \(\mathbb G_m \times \bar s\).

- `zeroInfinitySingularPoint h` is the image of the closed pair
  \((0,\infty')\) as a singular point, given the proof `h` that it lies
  outside \(\mathbb G_m \times \bar s\) (the first clause of
  `InfiniteFourierGmSingularPointsStatement`). That it lies over
  \(\bar s\) is `localFourierGlobalStrictPoint_zeroInfinity_comp`.
- `finite_infiniteFourierSingularPoints_gmOpen`: there are finitely many
  singular points. This is the first clause of
  `infiniteFourierSupportGeometry` for the nonempty open \(\mathbb G_m\).
- `infiniteFourierVanishingStalk ℓ ψ K j` is degree \(-1\) of the stalk at
  the singular point `j` of the vanishing cycles
  `infiniteFourierChartVanishingCycles ℓ ψ K`, written as
  `pointCohomologyFunctor` applied to the derived pullback to the point.
- `isZero_singularPointStalkCohomology_of_eq` and
  `isZero_singularPointStalkCohomology_of_ne`: if degree \(-1\) of the
  stalk at the image of \((\infty,\infty')\) vanishes and
  `InfiniteFourierGmSingularPointsStatement` holds, then degree \(-1\)
  of the stalk vanishes at every singular point other than
  `zeroInfinitySingularPoint`. By that proposition such a point is the
  image of \((\infty,\infty')\).
- `isIso_homology_infiniteFourierStalkRestriction_zeroInfinity`: let the
  fan of the restrictions `infiniteFourierStalkRestriction ℓ ψ K x`, from
  the stalk at \(\bar s\) of `infiniteFourierTargetNearbyCycles ℓ ψ K` to
  the stalks at the singular points \(x\), be a limit. This is the
  product clause of `IsInfiniteFourierStationaryPhase` for the open
  \(\mathbb G_m\). Under the two hypotheses above, degree \(-1\) of the
  restriction to the stalk at \((0,\infty')\) is an isomorphism.

## Proof

The functor `pointCohomologyFunctor ℓ (strictResidueRing k) (-1)` is
additive (`additive_pointCohomologyFunctor`), and the fan is finite.
`Fan.IsLimit.isIso_map_proj_of_isZero` applies with \(j_0\) the point
\((0,\infty')\): every other factor has zero degree \(-1\) cohomology.
The image of the projection at \(j_0\) is the image of
`pointComplexMap` of the restriction under the degree \(-1\) homology,
so it is an isomorphism.
