# A short five lemma for extensions built from two-cocycles

The module `Langlands.GroupTheory.CocycleExtensionBijective` proves the short five lemma in the
form needed to compare the extension `c.Extension` of a normalized two-cocycle (module
`Langlands.GroupTheory.CocycleExtension`) with a group extension in Mathlib's sense
(`GroupExtension`, module `Mathlib.GroupTheory.GroupExtension.Defs`).

## Setting

- `G` is a group, `A` a commutative group with a distributive action of `G`, and
  `c : NormalizedTwoCocycle G A`. The group `c.Extension` has the inclusion
  `inl c : A →* c.Extension`, the projection `projection c : c.Extension →* G` and the
  set-theoretic section `sectionMap c : G → c.Extension`.
- `S : GroupExtension A E H` is a short exact sequence `1 → A → E → H → 1` of groups, with
  inclusion `S.inl` and projection `S.rightHom`.
- `φ : G →* H` is a homomorphism and `f : c.Extension →* E` satisfies
  `S.rightHom (f x) = φ (projection c x)` for all `x` (it lies over `φ`) and
  `f (inl c a) = S.inl a` for all `a` (it is the identity on `A`).

Neither extension needs to be central and no compatibility of the actions is assumed; only the
two displayed identities are used.

## Results

- `Langlands.NormalizedTwoCocycle.Extension.bijective_of_groupExtension`: if `φ` is bijective,
  then `f` is bijective.
- `Langlands.NormalizedTwoCocycle.Extension.mulEquivOfGroupExtension`: the group isomorphism
  `c.Extension ≃* E` given by `MulEquiv.ofBijective` from the previous result, and
  `mulEquivOfGroupExtension_apply`, which says that it agrees with `f`.

## Proof

**Injective.** By `injective_iff_map_eq_one` it suffices to show that `f x = 1` implies
`x = 1`. If `f x = 1`, then `φ (projection c x) = S.rightHom (f x) = 1 = φ 1`, so
`projection c x = 1` because `φ` is injective. By `range_inl_eq_ker_projection`, `x = inl c a`
for some `a`. Then `S.inl a = f (inl c a) = 1 = S.inl 1`, so `a = 1` because `S.inl` is
injective (`S.inl_injective`), and `x = inl c 1 = 1`.

**Surjective.** Let `y ∈ E`. Since `φ` is surjective, `S.rightHom y = φ g` for some `g ∈ G`.
The element `(f (sectionMap c g))⁻¹ * y` lies in the kernel of `S.rightHom`, because
`S.rightHom (f (sectionMap c g)) = φ (projection c (sectionMap c g)) = φ g`. By
`S.range_inl_eq_ker_rightHom` it equals `S.inl a` for some `a ∈ A`. Then
`f (sectionMap c g * inl c a) = f (sectionMap c g) * S.inl a = y`.

## Mathematical origin

This is the short five lemma for group extensions: a morphism of short exact sequences
`1 → A → X → G → 1` and `1 → A → E → H → 1` that is the identity on `A` and bijective on the
quotients is bijective in the middle. It is standard; the module states it for the two
interfaces to extensions used in the Library, the cocycle extension `c.Extension` and Mathlib's
`GroupExtension`.
