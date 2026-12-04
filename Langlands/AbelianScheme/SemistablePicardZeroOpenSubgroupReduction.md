# From the Picard identity component to a group scheme

`Langlands.AbelianScheme.semistablePicardZeroOpenSubgroup_of_algebraicSpace`
proves that `SemistablePicardZeroAlgebraicSpaceStatement` and
`DiscreteValuationGroupSpaceSchemeStatement` together imply
`SemistablePicardZeroOpenSubgroupStatement`.

The first hypothesis concerns a discrete valuation ring `V` and a semistable
curve `x : X ⟶ Spec V`. It supplies three objects:

- an fppf sheaf `H` on schemes over `Spec V`;
- a presheaf `G` of commutative groups with `ι : G ⋙ forget ≅ H`;
- a morphism `ψ : H ⟶ Pic_{X/V}`.

These satisfy six conditions:

1. `ψ` is an open immersion.
2. On `T`-points, `ψ ∘ ι` is a group homomorphism into
   `picardFunctorGrp x`.
3. `H` is an algebraic space.
4. The diagonal of `H` is a closed immersion.
5. `H` has an étale surjective atlas by a scheme that is smooth and
   quasi-compact over `Spec V`.
6. Every scheme representing the restriction of `H` along a field point
   `Spec K ⟶ Spec V` is connected.

The second hypothesis is the scheme representability theorem over a discrete
valuation ring. Let `H` be an fppf sheaf over `Spec V` whose underlying
presheaf carries a presheaf-of-groups structure. Suppose `H` is an algebraic
space with closed diagonal and an étale surjective atlas by a scheme that is
smooth and quasi-compact over `Spec V`. Then `H` is represented by a scheme
`P` over `Spec V` that is smooth, separated and quasi-compact.

The conclusion is the target statement. For every discrete valuation ring `V`
and semistable curve `x : X ⟶ Spec V`, there are a commutative group scheme
`G` over `Spec V` and a morphism `φ` from its functor of points to
`Pic_{X/V}` with three properties:

- the structure morphism of `G` is smooth, separated, quasi-compact and
  geometrically connected;
- `φ` is an open immersion;
- on `T`-points for every `T` over `Spec V`, `φ` is a group homomorphism into
  `picardFunctorGrp x`.

## Proof

The second hypothesis is applied to `H` with the group presheaf obtained from
`G` by forgetting commutativity. It gives a smooth separated quasi-compact
scheme `P` and a representation of `H` by `P`. Transporting the commutative
group law of `G` along that representation (`CommGrpObj.ofRepresentableBy`)
makes `P` a commutative group scheme, and `φ` is the representing isomorphism
followed by `ψ`. The remaining conditions follow from this construction.

- **Open immersion.** Open immersions of presheaves are stable under
  precomposition with an isomorphism, so `φ` is an open immersion.
- **Group homomorphism.** The group law on `T ⟶ P` makes the representing
  bijection with `G(T)` a homomorphism. Composing it with the homomorphism
  from condition 2 gives a homomorphism that agrees with `φ` on every point.
- **Geometric connectedness.** Take a field `K` and a pullback square
  exhibiting a scheme `Q` over `Spec K` as the fibre of `P` over
  `t : Spec K ⟶ Spec V`. The base change of `P` along `t` represents the
  restriction of `H` (`representedBaseChangeIso`), so condition 6 makes it
  connected. `Q` is homeomorphic to it through the canonical isomorphism of
  the pullback square, so `Q` is connected as well.

## Source

The fibrewise open subgroup is the one described in Bosch, Lütkebohmert and
Raynaud, *Néron Models* (1990), `bosch-lutkebohmert-raynaud-1990-neron-models`,
§8.4 after Theorem 3 (printed p. 233, PDF p. 240). The target is §9.4,
Theorem 1 (printed p. 259, PDF p. 266). The scheme representability step used
here is §6.6, Corollary 3 (printed p. 164, PDF p. 171), specialized to the
spectrum of a discrete valuation ring. The source's own proof of §9.4,
Theorem 1 uses §9.3, Theorem 7 instead.
