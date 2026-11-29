# Pulling back equivariant line bundles along relation-preserving chart maps

Let `E` and `E'` be étale equivalence relations, `B : EquivariantLineBundle E`, and
`f : E'.U ⟶ E.U` a map of charts such that `E'.Related a b` implies
`E.Related (a ≫ f) (b ≫ f)` for all test-scheme points (`hf`). This module constructs the
pulled-back equivariant line bundle `B.comap f hf` on `E'`, with underlying bundle `f^*B`.
It is internal derived content: the usual pullback of a descent datum along a morphism of
relations, written for the all-test-point presentation of `EquivariantLineBundle`.

## Transport up to equal composites

`transport_hom_eq_transport` shows that, for `k : W ⟶ T`, points `a b : T ⟶ E.U` and maps
`x y : W ⟶ E.U` with `k ≫ a = x` and `k ≫ b = y`, the module map underlying
`B.transport x y` is the module-level transport `Langlands.Scheme.Modules.transport k`
(of `Modules.PullbackTransport`) of the module map underlying `B.transport a b`. After
substituting the equations this is the field `transport_precompose` of `B`, with the
composition isomorphisms of `Modules.transport` identified with Mathlib's
`Scheme.Modules.pullbackComp` by `compIso_hom` and `RigidifiedModule.compHom_rfl`.

## The pulled-back transports

`comapTransport B f hf a b h` is the isomorphism `a^*(f^*B) ≅ b^*(f^*B)` given by the
composition isomorphism `a^*(f^*B) ≅ (a ≫ f)^*B` (`LineBundle.pullbackComp`), then
`B.transport (a ≫ f) (b ≫ f)`, then the inverse composition isomorphism for `b`.
`comapTransport_hom` records its module map.

- `comapTransport_self` follows from `transport_self` of `B`.
- `comapTransport_trans` follows from `transport_trans` of `B`, since the inner
  composition isomorphisms cancel.
- `comapTransport_precompose` is the precomposition law. The point `(k ≫ a) ≫ f` is not
  syntactically `k ≫ (a ≫ f)`, so `transport_hom_eq_transport` writes the transport of `B`
  on `((k ≫ a) ≫ f, (k ≫ b) ≫ f)` as a module transport along `k`. The remaining
  identity between composition isomorphisms is the associativity of the generalized
  comparison maps, the published `RigidifiedModule.compHom_assoc`, applied to `k`, `a`,
  `f` and to `k`, `b`, `f`.

`comap B f hf` is the equivariant line bundle on `E'` with bundle `f^*B` and transports
`comapTransport`; `comap_bundle` and `comap_transport` record its two parts.
