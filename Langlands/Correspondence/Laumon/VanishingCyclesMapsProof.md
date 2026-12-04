# Maps on the chosen vanishing cycles of strict charts

`vanishingCyclesMaps` proves `VanishingCyclesMapsStatement`. For every strict chart, it gives
maps on the chosen vanishing cycles with functoriality in the input, the arithmetic action,
and compatibility with derived extension of coefficients. The coefficient maps apply to
arbitrary homomorphisms of commutative condensed coefficient rings.

`vanishingCyclesFunctorialCone` constructs the functorial cone system. The generic projection
is weakly étale by `strictTraitGenericPointsWeaklyEtale`, so the mapping cone of the ordinary
specialization unit on K-injective complexes gives a functorial cone of derived specialization.
`chartConeSystem_isEquivariant` gives its arithmetic action. For each coefficient map, the
comparison of its triangles is obtained from the restriction-of-scalars isomorphism by
inverting it and taking its mate along the derived coefficient adjunctions. The compatibility
with the arithmetic exchange and transitivity of these comparisons follow from pasting the
ordinary comparisons on cochain complexes before taking mates.

`vanishingCyclesMapsReduction` transports this system to the chosen vanishing-cycle triangles
along comparison isomorphisms that are identities on the first two vertices. It uses zero
maps for the generic comparison field, which `VanishingCyclesMapsStatement` leaves free.
