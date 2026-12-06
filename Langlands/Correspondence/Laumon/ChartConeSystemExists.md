# The system of maps transported from the cones of specialization

Let `X` be a chart over a ring `A`, with structure map `f : X ⟶ Spec A` and a
ring map `ι : A → endStrictRing k`. Assume the statement
`StrictTraitGenericPointsWeaklyEtaleStatement`. Then
`exists_isSystem_strictChartConeSystem` gives a system of maps
`S : VanishingCyclesMaps ι f` (that is, `S.IsSystem` holds) with two explicit
components:

- its map `S.map Λ v` of vanishing cycles is the map transported from the
  functorial specialization cone `chartSpecializationCone` to the chosen
  vanishing-cycles triangles;
- its arithmetic action `S.act Λ B σ hσ` is transported in the same way from
  the third vertex of the action triangle `chartActTriangle`.

These formulas let other modules compute with the system: the naturality and
Galois laws of the pushforward exchange on strict charts are stated for exactly
these maps.

The proof takes the maps, the action and the coefficient maps of the cone
system `chartConeSystem`, built with the coefficient maps
`chartConeCoefficient`. The system's remaining component, the comparison with
the algebraic generic fibre, is chosen as follows. For each `K`, the lemma
`exists_chartVanishingTriangle_hom_algebraic` gives a morphism from the chosen
vanishing-cycles triangle to the algebraic one with first vertex the identity
and second vertex `nearbyGenericFibreComparison`. The comparison is the third
vertex of this morphism.

The four conditions of `IsSystem` then follow from the Library:

- functoriality from `toMaps_isFunctorial`;
- equivariance from `chartConeSystem_isEquivariant`;
- coefficient compatibility from `chartConeSystem_isCoefficientCompatible`;
- compatibility with the generic fibre from
  `VanishingCyclesMaps.isGenericCompatible_of`, using the chosen morphisms of
  triangles and `nearbyGenericFibreComparison_spec`.

The two formulas hold by definition.
