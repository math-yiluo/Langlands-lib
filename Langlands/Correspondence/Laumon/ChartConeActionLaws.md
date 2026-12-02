# Equivariance of the strict-chart specialization cone

For a strict chart `f : X ⟶ Spec A` with base map `ι : A →+* endStrictRing k`,
assume `h : StrictTraitGenericPointsWeaklyEtaleStatement`. The morphism
`chartActTriangle Λ f h B σ hσ` goes from the pullback along the arithmetic
map `s_σ` of the triangle of `chartSpecializationCone Λ f h` at `B^nr` to the
same cone triangle at `B^nr`. It applies `FunctorialCone.exchangeTriangle`
to `chartExchange` and to the inverse comparison of the pullback of `B^nr`
along the arithmetic map of the total space with `B^nr`. Its first and
second components are `specialFibreAction` and `nearbyCyclesAction`. Its
third component equals `chartAct`.

Both triangles are distinguished because derived pullback is triangulated.
The first two components are isomorphisms, so the third one is also an
isomorphism. The composition law for `chartAct` transfers to the third
component. For `τ = 1`, the special-fibre map is the identity. Cancelling
the invertible third component in its composition law with itself and
using naturality of `leftDerivedUpperStarId` identifies the component with
the canonical identity pullback comparison.

`chartConeSystem f h coeff` uses `chartSpecializationCone` for every
coefficient ring and the third components of `chartActTriangle` for its
action. It takes the coefficient comparison maps as an argument.
`chartConeSystem_isEquivariant` proves the triangle, identity, composition
and naturality clauses of `VanishingCyclesConeSystem.IsEquivariant` for
every such family of coefficient maps. Naturality in the complex `B` on
`X` follows from `chartAct_naturality`.

The construction realizes equivariance on complexes before passing to
derived categories. The same principle underlies the equivariant
specialization triangle of SGA 7 II, Exposé XIII, (1.4.2)–(1.4.2.2),
pp. 97–98, and the vanishing-cycles comparison in Laumon (1987),
(2.4.2.1), p. 162. Here the cone is computed by mapping cones on
K-injective complexes.
