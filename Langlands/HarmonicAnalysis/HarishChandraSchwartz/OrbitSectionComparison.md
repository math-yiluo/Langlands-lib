# Smooth orbit sections from a fiberwise comparison

This module turns a fiberwise comparison of two unitary twist orbits into a
linear equivalence of smooth orbit sections and of each level
`C^∞(O,P)^{H×H}`. It is generic: the parabolic decompositions `h`, `h'`, the
inducing representations `π`, `π'` and the unramified character families `ν`,
`ν'` are arbitrary, and nothing about intertwining operators is used.

## Data

- `Φ : UnitaryOrbitRepresentative ν π → UnitaryOrbitRepresentative ν' π'`, a
  map of actual inducing representatives;
- `T A`, an intertwining map from the normalized product-induced coefficient
  fiber `productInducedCoefficientObject h hU A.val.obj` to the fiber at `Φ A`;
- `hcover`: every target representative is equivalent, as an inducing
  representation, to `Φ A` for some `A`.

## Coherent sections

`sectionComparison` sends an all-representative section `q` to the section
whose value at `B` is `T A₀ (q A₀)` for a chosen `A₀` with `Φ A₀ ≅ B`
(`coverRepresentative`), carried to `B` by the coefficient transport along a
chosen equivalence (`coverEquiv`). Two further hypotheses are used:

- `hnat`: every equivalence `A ≅ B` of source representatives has an
  equivalence `Φ A ≅ Φ B` making `T` commute with the coefficient transports;
- `hreflect`: an equivalence `Φ A ≅ Φ B` gives one `A ≅ B`.

With them, `sectionComparison_apply_of_equiv` shows that on a coherent
section the value at `B` can be computed through any `A` and any equivalence
`Φ A ≅ B`. This uses that the transport between irreducible representatives
does not depend on the chosen equivalence
(`productInducedCoefficientTransport_independent`). Consequences:
`sectionComparison_coherent` (coherent sections go to coherent sections) and
`sectionComparison_apply_map` (the value at `Φ A` is `T A (q A)`).
`sectionComparison_action` states that the map commutes with the full product
action of `G × G`, since each `T A` and each transport is an intertwining map.

If every `T A` is bijective (`hbij`), `fiberComparisonInverse` is the inverse
fiber map, and `sectionComparisonInverse` sends `w` to `A ↦ (T A)⁻¹ (w (Φ A))`.
It maps coherent sections to coherent sections
(`sectionComparisonInverse_coherent`), commutes with the product action
(`sectionComparisonInverse_action`), and is a two-sided inverse on coherent
sections (`sectionComparisonInverse_sectionComparison`,
`sectionComparison_sectionComparisonInverse`).

## Smooth sections

Smooth sections are the coherent sections whose compact restrictions along
the torus parametrization `e` form a finite smooth family.
`parameterCompactRestriction` is the compact restriction of the fiber at the
torus parameter `z`.

`sectionComparison_mem_smooth` gives a criterion for the comparison to
preserve smooth sections. It needs
- a parameter change `ψ : (J' → Circle) → J → Circle` such that `F ∘ ψ` is a
  finite smooth family whenever `F` is;
- equivalences `β z'` from `Φ` of the source representative at `ψ z'` to the
  target representative at `z'`;
- an operator family `Θ` between the compact pictures that is locally smooth
  (`IsLocallySmoothFamily`) and is the chart expression of the comparison: the
  compact restriction of the transported value `T (v)` at `z'` is
  `Θ (ψ z')` applied to the compact restriction of `v` at `ψ z'`.

Then the compact restriction of the compared section is the composition with
`ψ` of `z ↦ Θ z (restriction of q at z)`, which is a finite smooth family.
`sectionComparisonInverse_mem_smooth` is the same criterion for the inverse,
with a parameter change `φ` in the other direction and equivalences `γ z`.

Given that both maps preserve smooth sections (`hsm`, `hsm'`),
`smoothSectionComparison` is the resulting linear equivalence of smooth
sections. `smoothSectionComparison_apply` (its underlying section is
`sectionComparison` of the underlying section) and
`smoothSectionComparison_apply_map` (its value at `Φ A` is `T A (q A)`) hold
by definition and by `sectionComparison_apply_map`.

## Levels

`sectionComparison_mem_level` and `sectionComparisonInverse_mem_level`: both
maps preserve the smooth sections fixed by an open subgroup `H × H`, because
they commute with the product action. `levelSectionComparison H` is the
induced linear equivalence of levels. It is the restriction of
`smoothSectionComparison` (`toSections_levelSectionComparison`) and commutes
with the inclusions of levels for `H' ≤ H`
(`inclusion_levelSectionComparison`); both identities hold by definition.

## Provenance

In Waldspurger, *La formule de Plancherel pour les groupes p-adiques* (2003),
§V.3 and §VI.3, normalized intertwining operators compare the spaces of
smooth sections over unitary orbits attached to associate parabolic data.
This module contains the formal part of that comparison: gluing over
representatives, the inverse, the product action, the smoothness criterion
in charts and the levels.
