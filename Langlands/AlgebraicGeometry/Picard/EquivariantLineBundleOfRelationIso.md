# Equivariant line bundles from an isomorphism on the relation scheme

This module builds a `Picard.EquivariantLineBundle E` from the classical descent datum of a
line bundle: an isomorphism `Θ : t^*L ≅ s^*L` on a scheme `R` presenting the relation,
subject to the cocycle condition. It also proves a criterion for the cocycle condition
on one universal composable pair, for rigidified isomorphisms whose global functions are
constant along a section. It is internal derived content: the transport on related
test-scheme points is the pullback of `Θ` along the point of `R` over the pair, the
usual passage from a descent datum on `R` to compatible isomorphisms on all points of
the relation. All transports are the module-level `Langlands.Scheme.Modules.transport g hu hv φ`
of `Modules.PullbackTransport`, which conjugates `g^* φ` by the canonical composition
isomorphisms attached to the equations `hu : g ≫ u = u'` and `hv : g ≫ v = v'`.

## Symmetry of relatedness

`EtaleEquivalenceRelation.symm_related` shows that `E.Related` is symmetric, from the
symmetry field of `E`.

## Relation transport (namespace `Picard.RelationIso`)

Throughout, `t s : R ⟶ U` are two maps of schemes and `L` is a line bundle on `U`.

`RelationCocycle L Θ`, for a morphism `Θ : t^*L ⟶ s^*L`, says: for every test scheme `T`,
points `a b c : T ⟶ U` and points `r₁ r₂ r₃ : T ⟶ R` over the pairs `(a, b)`, `(b, c)`
and `(a, c)`, transport of `Θ` along `r₁` followed by transport along `r₂` equals
transport along `r₃`. When `(t, s)` is the relation map of an equivalence relation and
`R ×_{s, U, t} R` is the scheme of composable pairs, this is the usual cocycle condition
`pr₁₃^*Θ = pr₂₃^*Θ ∘ pr₁₂^*Θ` evaluated on all points.

`relationCocycle_of_universal` reduces the cocycle condition to one triple. Suppose
points of `R` are determined by their projections (`hext`), and `q₁ q₂ q₃ : Y ⟶ R` are a
composable pair with a point `q₃` over the composite such that every composable pair of
points of `R` factors through `(q₁, q₂)` along some `k : T ⟶ Y`. If the cocycle identity
holds for `q₁ q₂ q₃`, then `RelationCocycle L Θ` holds. The proof factors a given pair
through `k`, identifies `k ≫ q₃` with the given third point by `hext`, and transports the
identity on `Y` along `k` with `transport_comp` and `transport_transport_eq`.

For an isomorphism `Θ`, `relationTransport Θ a b h` is the transport of `Θ.hom` along the
point of `R` over `(a, b)` chosen from the existence statement `h`.
`relationTransport_eq` shows that, under `hext`, it equals transport along any point of
`R` over `(a, b)`. Under the cocycle condition, `relationTransport_trans` composes two
relation transports, and `relationTransport_self` shows that relation transport on a
diagonal pair is the identity: it is idempotent by the cocycle condition and invertible.
`relationTransport_precompose` shows that, under `hext`, relation transport on the
precomposed pair `(k ≫ a, k ≫ b)` is the transport along `k` of relation transport on
`(a, b)`, again by `transport_transport_eq`.

## Rigidified isomorphisms

Let `ε : S₀ ⟶ Z` be a map and `M` a rigidified module along `ε`; let `t s : R ⟶ Z`,
`e : V ⟶ R`, `g₁ g₂ : V ⟶ S₀` with `comm₁ : e ≫ t = g₁ ≫ ε` and `comm₂ : e ≫ s = g₂ ≫ ε`.
`IsRigidified M comm₁ comm₂ Θ` says that `e^*Θ` carries the rigidification of the
rigidified pullback of `M` along `(t, g₁)` to that of the rigidified pullback along
`(s, g₂)`. `IsRigidified.transport_eq` is the published
`transport_sectionMap_comp_of_hom_comp` in this notation: along a point `r` of `R` that
factors through `e`, the transported section map of `M` followed by transport of `Θ` is
the canonical unit comparison followed by the transported section map.

`IsRigidified.cocycle` proves the cocycle identity on a universal triple
`q₁ q₂ q₃ : Y ⟶ R` from rigidity, when `M` is locally free of rank one, `Θ` is an
isomorphism, and there are a map `pr : Y ⟶ W` inducing an isomorphism on global
functions and a section `σ` of `pr` along which the three points `σ ≫ qᵢ` factor through
`e` with compatible coordinates `a₁ a₂ a₃ : W ⟶ S₀`. The proof:

- writes `φ₁ = transport q₁ Θ ≫ transport q₂ Θ` as `d • φ₂` with `φ₂ = transport q₃ Θ`
  and `d` a global function on `Y`, by `exists_eq_smul_id_of_isLocallyFreeRankOne`
  applied to `φ₁ ≫ φ₂⁻¹`;
- transports both sides along `σ` and evaluates them against the transported section
  map of `M` with `IsRigidified.transport_eq` and `unitTransfer_comp`, which shows that
  `σ^*φ₁ = σ^*φ₂`, so `σ^*d` acts as `1` and hence `σ^*d = 1` by
  `smul_id_injective_of_isLocallyFreeRankOne`;
- concludes `d = 1` because `pr.appTop` is an isomorphism with inverse `σ.appTop`.

`relationCocycle_forget_of_universal` restates `relationCocycle_of_universal` for the
line bundle underlying a rigidified line bundle.

## The equivariant line bundle (namespace `Picard.EquivariantLineBundle`)

Let `E` be an étale equivalence relation, `t s : R ⟶ E.U` maps such that `E.Related a b`
holds exactly when some point of `R` lies over `(a, b)` (`hrel`), with points of `R`
determined by their projections (`hext`), and `Θ : t^*L ≅ s^*L` satisfying
`RelationCocycle L Θ.hom`. The presentation `(R, t, s)` is a parameter separate from
`(E.R, E.t, E.s)`, so that maps which present the relation without being syntactically
the projections of `E`, such as the source and target of a descent datum, can be used
directly.

- `relationTransport_comp_symm`: relation transport on `(a, b)` followed by relation
  transport on `(b, a)` is the identity, by `relationTransport_trans` and
  `relationTransport_self` with reflexivity of `E`.
- `relationTransportIso hrel Θ hΘ a b h` is the isomorphism of line bundles with
  `relationTransport` on `(a, b)` as forward map and `relationTransport` on `(b, a)` as
  inverse; `relationTransportIso_hom` records its forward map.
- `relationTransportIso_self`, `relationTransportIso_trans` and
  `relationTransportIso_precompose` are the three laws of `EquivariantLineBundle`. The
  first two follow from `relationTransport_self` and `relationTransport_trans`. For the
  third, `relationTransport_precompose` rewrites the left side as a transport along `k`,
  and the composition isomorphisms in `Modules.transport` are identified with those of
  `Scheme.Modules.pullbackComp` (by `compIso_hom` and `RigidifiedModule.compHom_rfl`),
  which underlie `LineBundle.pullbackComp`.
- `ofRelationIso hrel hext Θ hΘ` is the equivariant line bundle with bundle `L` and these
  transports; `ofRelationIso_bundle` and `ofRelationIso_transport` record its two parts.
