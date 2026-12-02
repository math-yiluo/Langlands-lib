# The locus of pairwise distinct points in a fibre power

The module `Langlands.AbelianScheme.CurveFiberPowerDistinctLocus` defines the
open subscheme of the fibre power `X^d` (`AlgebraicGeometry.fiberPower f d`)
where the coordinates have pairwise different graph points. For a smooth
geometrically integral curve over a field it shows that this subscheme is
scheme-theoretically dense.

## Contents

- `nonempty_iInter_of_isOpen` shows that finitely many nonempty open sets in
  an irreducible topological space have a common point.

Let `f : X ⟶ S` be a morphism and `d : ℕ`.

- `fiberPowerGraph f d i : X^d ⟶ X ×_S X^d` is the graph
  `⟨prᵢ, 𝟙⟩` of the `i`-th coordinate `prᵢ = fiberPowerProj f d i` (module
  `Langlands.AbelianScheme.CurveFiberPowerCoordinates`), the abbreviation
  `graphSection f prᵢ _` of `Langlands.AbelianScheme.CurveGraphProductLocal`.
- By `isClosed_fiberPowerGraph_eq`, for `f` separated, the set of points `z` with
  `fiberPowerGraph f d i z = fiberPowerGraph f d i' z` is closed. It is the
  preimage under the `i`-th graph of the image of the `i'`-th graph, which is
  a closed immersion. A graph point determines its base point
  (`graphSection_eq_of_eq`).
- `fiberPowerDistinctLocus f d : (fiberPower f d).left.Opens`, for `f`
  separated, is the open set of points `z` such that
  `fiberPowerGraph f d i z ≠ fiberPowerGraph f d i' z` whenever `i ≠ i'`
  (`mem_fiberPowerDistinctLocus`). It is a finite intersection of complements
  of the closed sets above.

Now take `c : C ⟶ Spec k` over a field `k`.

- By `exists_fiberPowerGraph_ne`, if `c` is smooth of relative dimension one and
  geometrically integral, then for `i ≠ i'` some point `z` of `C^d` has
  `fiberPowerGraph c d i z ≠ fiberPowerGraph c d i' z`. Otherwise the
  coordinates `prᵢ` and `pr_{i'}` agree as maps of points. Pulling back along
  the point of `C^d` over `C ×_k C` whose `i'`-th coordinate is the second
  projection and whose other coordinates are the first projection
  (`fiberPowerTuple`), the two projections `C ×_k C ⟶ C` would agree on
  points. Every pair of points of `C` is the pair of projections of a point of
  `C ×_k C` (`Scheme.Pullback.exists_preimage_pullback`), so `C` would have
  at most one point. This contradicts
  `exists_not_isClosed_singleton_of_smoothOfRelativeDimension_one`
  (`WeilConjectures/AlgebraicGeometry/Hilbert/Curve.lean`), which gives a
  non-closed point of the curve.
- By `fiberPowerDistinctLocus_nonempty`, if `c` is also separated, the locus
  is nonempty. For each pair `i ≠ i'` the set where the two graph points
  differ is open and nonempty. `C^d` is integral (`isIntegral_fiberPower`),
  hence irreducible, so these finitely many sets meet.
- Under these hypotheses the instance
  `isSchemeTheoreticallyDominant_fiberPowerDistinctLocus` makes the inclusion
  scheme-theoretically dominant. A nonempty open subset of an irreducible space is dense, and a
  dominant morphism to a reduced scheme is scheme-theoretically dominant
  (Mathlib's `IsSchemeTheoreticallyDominant.of_isDominant`).

## Mathematical origin

The construction removes the coincidence locus for each pair of
coordinates. Closedness comes from the separatedness of the curve, and
integrality of `C^d` turns the nonemptiness of the common complement into
scheme-theoretic density.
