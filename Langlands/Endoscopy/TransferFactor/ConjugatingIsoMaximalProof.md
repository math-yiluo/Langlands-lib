# Tori conjugate to the pinned torus are maximal: proof

Module `Langlands.Endoscopy.TransferFactor.ConjugatingIsoMaximalProof`.

`Langlands.Endoscopy.TransferFactor.conjugatingIsoMaximalTorus` proves
`ConjugatingIsoMaximalTorusStatement.{u}` (module
`Langlands.Endoscopy.TransferFactor.ConjugatingIsoMaximal`). Let `K` be a separable closure of
`F`, `G` a connected reductive group over `F`, affine and locally of finite type over `Spec F`,
and `d : GaloisPinningData F K G` pinning data with pinned maximal torus `ῑ : T̄ → G_K`
(`d.toSplitPinning.inclusion`). Let `i : T → G` be a homomorphism from a commutative group
scheme over `F`, `h ∈ G(K)` and `e : T̄ ≅ T_K` with `IsConjugatingIso d i h e`: for every
`K`-point `t̄` of `T̄`, `i(e(t̄)) = h ῑ(t̄) h⁻¹` in `G(K)`. Then `i` is a maximal torus of `G`
(`IsMaximalTorus i`).

This is the situation of Langlands–Shelstad, *On the definition of transfer factors*, Math.
Ann. 278 (1987), §2.3, where `T` is a maximal torus of `G` and `h` conjugates a pinned maximal
torus `T̄` onto `T` over `K`. The statement's page gives the provenance; the proof below shows
that the condition on `K`-points alone forces `T` to be a maximal torus.

## Implemented proof

**From points to morphisms.** `IsConjugatingIso.groupHom_comp_baseChange_eq` proves, under
`IsConjugatingIso d i h e`,

`groupHom e.hom ≫ i_K = ῑ ≫ (G_K.innerIso g).hom`, where `g = (basePoints F K G).symm h`,

that is `i_K ∘ e = Int(g) ∘ ῑ` as homomorphisms `T̄ → G_K`; here `basePoints` identifies the
`K`-points of `G_K` with `G(K)` as groups.

1. `T̄` is a split torus over `K` (`d.toSplitPinning.isSplitTorus`), hence smooth
   (`IsSplitTorus.smooth`) and reduced (`SmoothReducedProof.isReduced_of_smooth_over_field`).
   `K` is separably closed, so the `K`-points of `T̄` are dense
   (`hasDenseRationalPoints_of_smooth_of_isSepClosed`). `G_K` is affine over `Spec K`, hence
   separated.
2. By `Grp.hom_ext` and `hom_ext_of_denseRationalPoints` it suffices to compare the two
   morphisms on each `K`-point `t` of `T̄`. Both sides are moved into `G(K)` by the injective map
   `basePoints`. The left side is `i(e(t))`, which `IsConjugatingIso` rewrites as
   `h ῑ(t) h⁻¹`. On the right side, `GroupScheme.comp_innerIso_hom` writes `t ≫ Int(g)` as
   conjugation by the constant point of `g`, which on the base test object is `g` itself;
   `basePoints` is multiplicative and sends `g` back to `h`.

**Maximality over `K`.** Let `ẽ : T̄ ≅ T_K` be `e` as an isomorphism of the underlying group
schemes. The equality above gives `i_K = ẽ⁻¹ ≫ ῑ ≫ Int(g)`. The pinned torus `ῑ` is a maximal
torus of `G_K` (`d.toSplitPinning.isMaximalTorus`). Composing with the automorphism `Int(g)` of
`G_K` keeps it maximal (`IsMaximalTorus.comp_iso`), and so does precomposing with the
isomorphism `ẽ⁻¹` of tori (`IsMaximalTorus.iso_comp`). Hence `i_K` is a maximal torus of `G_K`.

**Descent to `F`.** `Spec K → Spec F` is flat and surjective
(`TorusExistence.flat_algebraBaseMap`, `TorusExistence.surjective_algebraBaseMap`) and
quasi-compact, so its base change `G_K → G` is too. The underlying morphism of `i_K` is the
base change of that of `i` along `G_K → G` (`baseChange_map_isPullback`). Closed immersions
satisfy fpqc descent (the instance
`isClosedImmersion_descendsAlong_surjective_inf_flat_inf_quasiCompact` of the module
`StacksFrontier.AlgebraicGeometry.Descent.FpqcLocalAtTarget`, Stacks Project Tag 02L6), and the
underlying morphism of `i_K` is a closed immersion because `i_K` is a maximal torus. So `i` is a
closed subgroup (`IsClosedSubgroup i`). Finally `IsMaximalTorus.of_baseChange` (module
`Langlands.GroupScheme.Torus.MaximalBaseChangeReflection`) turns the closed subgroup `i`, whose
base change to `K` is a maximal torus, into a maximal torus of `G`.

The hypotheses that `G` is connected reductive and locally of finite type are not used by the
proof.

## Declarations

- `IsConjugatingIso.groupHom_comp_baseChange_eq`: the equality `i_K ∘ e = Int(g) ∘ ῑ` of
  homomorphisms `T̄ → G_K` for a conjugating isomorphism; it needs only `IsSepClosure F K` and
  `IsAffineHom G.X.hom`.
- `conjugatingIsoMaximalTorus`: the proof of `ConjugatingIsoMaximalTorusStatement`.

Two private auxiliaries support them: an instance that `G_K` is affine over `Spec K`, and
`torusGroupIso`, an isomorphism of commutative group schemes viewed as an isomorphism of the
underlying group schemes.
