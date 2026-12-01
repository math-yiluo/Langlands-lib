# Proper exchange of vanishing-cycles triangles with changed coefficients

Module `Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeCoefficients`. It proves the
fourth part of the Library statement
`Langlands.Henniart.Laumon.VanishingCyclesProperExchangeStatement` (module
`Langlands.Correspondence.Laumon.VanishingCycles`), as the theorem
`exists_properExchange_extendScalars`.

The part says that a proper exchange of vanishing-cycles triangles with coefficients `Λ` gives
one with coefficients `Λ'`, for a change of coefficients `α : Λ ⟶ Λ'`, whose third component
corresponds to the given one under the coefficient comparisons of vanishing cycles. The third
component of a morphism of triangles is not determined by the other two, so the new morphism is
built from the given one by transport along the coefficient comparisons of the triangles, as
described in the section "Why the existence statements hold" of the page of
`Langlands.Correspondence.Laumon.VanishingCycles`. There is no classical counterpart stated as
such: SGA 7 XIII works with one coefficient ring at a time.

## Setting

Let `α : Λ ⟶ Λ'` be a morphism of commutative condensed rings (`IsMonHom α`) and `T` the derived
extension of scalars along `α`. Take two charts with trait models `M₁ = traitNearbyModel ι₁ f₁`
and `M₂ = traitNearbyModel ι₂ f₂`, a morphism of models `φ : M₁.Hom M₂ a a'`, the special-fibre
square `sq : CommSq M₁.i a' a M₂.i`, maps `S₁`, `S₂` on the vanishing cycles of the two charts
with `S₁.IsSystem` and `S₂.IsSystem`, and a complex `K` on the first strict chart with
coefficients `Λ`. As on the page of `Langlands.Correspondence.Laumon.VanishingCyclesCoefficientExchange`,
`P_h` is `derivedUpperStarExtendScalarsIso α h`, `ρ_h` is
`derivedUpperStarExtendScalarsPushHom α h` and `c_m` is `chartNearbyCyclesCoefficientMap f_m α`.

## Results

- `commShift_derivedUpperStarExtendScalarsPushHom`: for every morphism of schemes `h`, the
  comparison `ρ_h : T Rh_* ⟶ Rh_* T` commutes with the shifts (`NatTrans.CommShift ρ_h ℤ`). It is
  the mate of `P_h⁻¹` along the derived adjunctions with coefficients `Λ` and `Λ'`, which commute
  with the shifts, and `P_h` commutes with the shifts (weil-conjectures'
  `ProEtale.CondensedRing.purity_commShift_derivedUpperStarExtendScalarsIso_hom`); so the
  weil-conjectures lemma `NatTrans.CommShift.mateEquiv` applies.
- `isIso_map_of_isFunctorial`: for `S` with `S.IsFunctorial`, the map `S.map Λ'' g` of an
  isomorphism `g` is an isomorphism, with inverse `S.map Λ'' (inv g)`, since `S.map` preserves
  identities and composition.
- `exists_properExchange_extendScalars`: if `ρ_a` at `K` and `c₂` at `Ra_* K` are isomorphisms,
  then for every morphism of triangles `θ` from the vanishing-cycles triangle of `Ra_* K` to
  `Ra'_*` of that of `K` with `IsVanishingCyclesProperExchange Λ φ sq K θ`, there is a morphism
  of triangles `θ'` from the vanishing-cycles triangle of `Ra_* T K` to `Ra'_*` of that of `T K`
  with `IsVanishingCyclesProperExchange Λ' φ sq (T K) θ'` and
  `IsProperExchangeCoefficientCompatible α S₁ S₂ a a' K θ.hom₃ θ'.hom₃`.

## Proof of `exists_properExchange_extendScalars`

The morphism is `θ' = γ⁻¹ ≫ T(θ) ≫ δ`, as follows.

- Part 1 of `S₂.IsCoefficientCompatible` at `Ra_* K` gives a morphism of triangles `θc` from `T`
  of the triangle of `Ra_* K` to the triangle of `T Ra_* K`, with components `P_{i₂}`, `c₂` and
  `S₂.coeff α`. Part 1 of `S₂.IsFunctorial` at `ρ_a` gives a morphism of triangles `θf` from the
  triangle of `T Ra_* K` to that of `Ra_* T K`, with components `Li₂^*(ρ_a)`, `Ψ₂(ρ_a)` and
  `S₂.map Λ' ρ_a`. Both are isomorphisms of triangles (`Triangle.isIso_of_isIsos`): `P_{i₂}` is an
  isomorphism, `c₂` is one by hypothesis and then `S₂.coeff α` by part 2 of
  `S₂.IsCoefficientCompatible`; the components of `θf` are images of the isomorphism `ρ_a`, the
  third by `isIso_map_of_isFunctorial`. Put `γ = θc ≫ θf`.
- Part 1 of `S₁.IsCoefficientCompatible` at `K` gives a morphism of triangles `θ₁` from `T` of
  the triangle of `K` to the triangle of `T K`, with components `P_{i₁}`, `c₁` and `S₁.coeff α`.
  The comparison `ρ_{a'}`, which commutes with the shifts, gives a morphism of triangles from
  `T Ra'_*` of the triangle of `K` to `Ra'_* T` of it; followed by `Ra'_*(θ₁)` it is `δ`.

The first two components of `θ'` are `β_{Λ'}` and `χ_{Λ'}` by the two identities
`baseChangeMap_extendScalars` and `pushforwardExchange_extendScalars` (module
`Langlands.Correspondence.Laumon.VanishingCyclesCoefficientExchange`), and its third component
satisfies `IsProperExchangeCoefficientCompatible` because `γ ≫ θ' = T(θ) ≫ δ`.

This bookkeeping is done in arbitrary categories with shifts:

- the private definition `mapTriangleCompHom ρ A` is the morphism of triangles
  `T₂(R A) ⟶ R'(T₁ A)` given by a natural transformation `ρ : R ⋙ T₂ ⟶ T₁ ⋙ R'` that commutes
  with the shifts; the compatibility with the third morphisms of the triangles is
  `NatTrans.shift_app_comm` for the shift by `1`;
- the private theorem `exists_triangle_hom_of_comp_hom` takes `θ`, isomorphisms of triangles
  `θc`, `θf`, a morphism of triangles `θ₁`, and the two identities on the first two components,
  and produces `θ' = (θc ≫ θf)⁻¹ ≫ T₂(θ) ≫ mapTriangleCompHom ρ A₁ ≫ R'(θ₁)` with the prescribed
  first two components and the identity on the third. It uses Mathlib's
  `Pretriangulated.comp_hom₁`, `comp_hom₂`, `comp_hom₃` and the cancellation lemmas
  `Iso.inv_hom_id_triangle_hom₁` and `Iso.hom_inv_id_triangle_hom₃`.

## Lean notes

The hypotheses obtained from `IsCoefficientCompatible`, `IsFunctorial` and the two identities of
part 3 are written with instances elaborated in the weil-conjectures package and in different
Library modules, which agree with those of the statement only after unfolding (for example two
forms of the coefficient monoid and of sheafification). Matching them directly against the
abstract lemma unfolds the projections `NatTrans.app`, `CategoryStruct.comp` and `Prefunctor.map`
before comparing their arguments, which exceeds the heartbeat limit in the elaborator and in the
kernel. The module therefore uses private definitions `appR`, `compR` and `mapR`, equal to these
projections by definition but not projections, and local tactics `regularize_at` and
`regularize_goal` that rewrite the hypotheses and the goal with them through type ascriptions.
The abstract lemma is stated with the same definitions, with the components of the morphisms of
triangles given by equations, and with the compatibilities with the shifts as arguments rather
than instances. The goal is closed with the local tactic `exact_aux`, which proves the
instantiated lemma as an auxiliary theorem over the local context so that the kernel checks it on
its own. The theorem needs `maxHeartbeats 1000000`.
