# Specialization on self models and base change maps

The self model `selfNearbyModel j i` of `VanishingCycles` uses the geometric generic
map `j` and special map `i` of the same space. Its specialization map is induced by the unit of
derived pullback and pushforward along `j`, as in SGA 7 XIII, (2.1.2.3). The following lemmas
work with arbitrary schemes and commutative condensed coefficient rings.

`selfModelSpecialization_naturality` applies the naturality of the unit and functoriality of
pullback along `i`. For `selfModelSpecialization_pullbackExchange`, the pullback exchange of a
morphism of self models is expressed using the generic and special pullback comparisons. The
unit equation for the generic mate and naturality of the special comparison give the
specialization equation. `selfModelSpecialization_equivariant` composes that equation for a
self-map with specialization naturality for an action on the input complex.

`baseChangeMap_app_paste_of_eq` uses `Adjunction.exchangeRight_app_paste` on the comparisons of
derived pullbacks. The comparison for the outside square is expressed using the given
factorization equalities of its horizontal arrows. Canceling the composition isomorphisms
gives the component formula with the inverse comparison on each side.

`baseChangeMap_app_extendScalars` takes mates of the derived pullback comparison cube under the
pullback and pushforward adjunctions, using `mateEquiv_app_cube`. Two vertical faces are the
pullback scalar-extension isomorphisms. The other two give the canonical pushforward mates,
which can be used without invertibility hypotheses. The component identity is arranged with
the forward pullback scalar comparisons.
