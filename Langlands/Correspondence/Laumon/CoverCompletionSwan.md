# The Swan conductor at a point of a finite cover, computed in the completion of the base

Module `Langlands.Correspondence.Laumon.CoverCompletionSwan`, namespace
`Langlands.Henniart.Laumon`.

## Statement

`CoverCompletionSwanStatement` (universes `u` of the curves and `v` of the representation
carrier). This module states it and does not prove it.

The data and the hypothesis on valuations are those of `CoverCompletionInvariantsStatement`
(module `Langlands.Correspondence.Laumon.CoverCompletionInvariants`): `τ`, a closed point `x`
with a completion choice `cx` (`F = LaurentSeries cx.datum.κ`), `s ∈ Gal(K(X)^sep/K(X))`, a
closed point `y` above `x`, a completion choice `c` at `y`, and the hypothesis that
`a ↦ cx.datum.sepValuation (s (τ a))` and `c.datum.sepValuation` have the same elements of value
at most one in `K(Y)^sep`. With `E = pointCoverCompletionField cx τ s`, its local-field
structure `S = localTopologicalData F E` installed with `letI`, and
`ψ = pointCoverCompletionHom cx τ s : Gal(F^sep/E) →* Gal(K(Y)^sep/K(Y))`,
`σ ↦ τ⁻¹ s⁻¹ φ(σ) s τ` (module `Langlands.Correspondence.Laumon.CoverCompletionField`), the
statement asserts, for every prime `ℓ` and every
`A : FiniteRepresentation (PadicAlgCl ℓ) Gal(K(Y)^sep/K(Y))`:

`ladicSwan (MonoidHom.id Gal(F^sep/E)) (restrict ψ A) =
  ladicSwan c.datum.φ⁻¹ (restrict ι_c A)`,

where `ι_c = AlgEquiv.restrictScalarsHom K(Y)` includes the decomposition group
`Gal(K(Y)^sep/placeDecompositionField Y c.W c.Q)` in `Gal(K(Y)^sep/K(Y))`. The left side is
Laumon's Swan conductor (`ladicSwan`, module `Langlands.Correspondence.Laumon.Slopes`) over the
local field `E`, with `F^sep` a separable closure of `E` (instance
`Langlands.FieldTheory.isSepClosure_intermediateField`). The right side is the Swan conductor at
`y` computed with `c`, as in `completionSwan` (module
`Langlands.Correspondence.Laumon.EulerPoincare`)
and in the terms `sw_y` of `InducedCompletionSwanStatement`. No continuity of `A` is assumed.

## Mathematical content

`ladicSwan` sees a representation only through the preimages of wild inertia, of the upper
ramification groups `G^μ` and of the groups `G^{μ+}` (`ladicSwan_eq_of_comap_eq`, module
`Langlands.Correspondence.Laumon.CompletionSwanIndependence`). The hypothesis says that the
place of `K(Y)^sep` defined by `E` through `ι ∘ s ∘ τ` is the place of `c`; so `ψ` is an
isomorphism of `Gal(F^sep/E)` onto the decomposition group of `c` (Serre, *Local Fields*
(`serre-1979-local-fields`), II §3, Theorem 1 and Corollary 4, printed pp. 30–31, at finite
levels). Composed with `c.datum.φ⁻¹`, it is the isomorphism of absolute Galois groups induced by
an isomorphism of valued fields `E ≅ κ_c((t))` between two completions of `K(Y)` at the same
place, extended to separable closures (uniqueness of the completion of a valued field; the
comparison
`PlaceCompletionDatum.exists_semilinear` of
`Langlands.Correspondence.Laumon.PlaceCompletionDatumComparison` for two Laurent series data).
The ramification filtration is defined by the valuation (IV §1 and §3, printed pp. 61–62 and
73–75), so such an isomorphism carries wild inertia and every `G^μ` and `G^{μ+}` of `E` onto
those of `κ_c((t))`, and the two Swan conductors agree.
