# Reduction of geometric tame Kummer cofinality to split covers

Module `Langlands.Correspondence.Laumon.TameKummerReduction`, namespace
`Langlands.Henniart.Laumon`.

`GeometricTameKummerCofinalityStatement` (module `Langlands.Correspondence.Laumon.TameCovers`)
says, for every algebraically closed field `κ`:

1. the Kummer covers `gmKummerCover κ n hn` (`u ^ n = x`, `ringChar κ ∤ n`) are connected and
   tame at `0` and at `∞`;
2. every connected finite étale cover of `𝔾_m` tame at `0` and at `∞` is isomorphic to one of
   them.

This module derives the statement from two hypotheses about covers *split at an end*
(`IsSplitCoverAt κ e E`, module `Langlands.Correspondence.Laumon.SplitCovers`: every point of
the fibre of `E` at the end point `gmEndPoint κ e` has its values in the end field). The two
hypotheses are the arguments of the main theorem; this module does not prove them.

## Definitions and lemmas

- `pointRingHom_comp`: for a point `s : Spec Ω → X` and `f : X → Y`, the ring map of `s ≫ f`
  (weil-conjectures's `Scheme.pointRingHom`) is `f^*` followed by the ring map of `s`.
- `gmPowPullback k N E` (an abbreviation): the pullback of a finite étale cover `E` of `𝔾_m` along the power map
  `gmPowMap k N : y ↦ y ^ N`, as a finite étale cover of `𝔾_m`. It is weil-conjectures's
  base-change functor `Scheme.FiniteEtale.pullback (gmPowMap k N)` applied to `E`: its total
  space is the fibre product `E ×_{𝔾_m, y ↦ y ^ N} 𝔾_m`, with the second projection.
- `surjective_appTop_of_mono`: for a monomorphism `i : P ⟶ Q` of finite étale covers of `𝔾_m`,
  `i^* : Γ(Q, 𝒪) → Γ(P, 𝒪)` is surjective. The underlying morphism is an étale monomorphism,
  hence an open immersion. It is finite, so its image is closed and it is a closed immersion.
  The cover `Q` is affine, being finite over the affine `𝔾_m`. So the closed immersion is
  surjective on global sections (Mathlib's `IsClosedImmersion.isAffine_surjective_of_isAffine`).
- `isSplitCoverAt_of_mono`: being split at an end passes from `Q` to a subobject `P`. The
  values of `Γ(P)` at a point `x` are values of `Γ(Q)` at the image point, by
  `surjective_appTop_of_mono` and `pointRingHom_comp`.
- `pointRingHom_specMap_comp'`, `affinePoint_ext`, `pointRingHom_specMap_isoSpec_inv`: precomposition
  with `Spec φ` composes the ring map with `φ`. Two points `Spec K → Y` of an affine scheme with
  the same ring map are equal. For affine `X` and `ψ : Γ(X) → K`, the point
  `Spec.map ψ ≫ X.isoSpec.inv : Spec K ⟶ X`, the composite of `Spec ψ : Spec K ⟶ Spec Γ(X)` with
  the inverse `Spec Γ(X) ⟶ X` of the canonical isomorphism, has ring map `ψ`.
- `isSplitCoverAt_gmPowPullback`: suppose the values of `Γ(E)` at every point of the fibre of
  `E` at `gmEndPoint k e ≫ gmPowMap k N` lie in the end field. Then `gmPowPullback k N E` is
  split at `e`. A point `x` of the fibre of the pullback at `gmEndPoint k e` gives the point `y`
  of `E` over `gmEndPoint k e ≫ gmPowMap k N` (`Scheme.FiniteEtale.pullbackFiberIso`). Since `E`
  is affine and the ring map of `y` takes values in the end field, `y` is the composite of
  `Spec Ω̄ → Spec (endField k)` (where `Ω̄ = AlgebraicClosure (endGenericClosure k)` is the field
  of the end point) with a point `y₀ : Spec (endField k) → E`. The end point
  `gmEndPoint k e` is the composite of the same map with `puncturedEndToGm k e`. The two morphisms
  `y₀ ≫ E.obj.hom` and `puncturedEndToGm k e ≫ gmPowMap k N` from `Spec (endField k)` to `𝔾_m`
  become equal after precomposition with `Spec Ω̄ → Spec (endField k)`, both being
  `gmEndPoint k e ≫ gmPowMap k N`. So their ring maps `Γ(𝔾_m) → endField k` agree after
  composition with the inclusion `endField k → Ω̄`
  (`pointRingHom_specMap_comp'`). This field map is injective, so the two ring maps are equal,
  and the two morphisms are equal because `𝔾_m` is affine (`affinePoint_ext`). So `y₀` and
  `puncturedEndToGm k e` define a point `x₀` of the pullback over the end field. Its composite
  with `Spec Ω̄ → Spec (endField k)` is `x`, and the ring map of `x` takes values in the end
  field.
- `gmKummerCoverHomOfLift k hN σ hσ`: a morphism `σ : 𝔾_m → E` with `σ ≫ (E → 𝔾_m) = gmPowMap k N`
  gives the morphism of finite étale covers `gmKummerCover k N hN ⟶ E`. It is the composite of
  `σ` with the inverse of the isomorphism `gmKummerIso k N : 𝔾_m ≅ {u ^ N = x}` of
  `Langlands.Correspondence.Laumon.GmKummerModel`, under which the projection of the Kummer
  cover is `gmPowMap k N` (`kummerToGm_gmPowMap`).
- `nonempty_hom_gmKummerCover_of_isIso`: if `i : P ⟶ gmPowPullback k N E` and the structure
  morphism `P → 𝔾_m` is an isomorphism, then there is a morphism `gmKummerCover k N hN ⟶ E`.
  The lift is `σ = (P → 𝔾_m)⁻¹ ≫ i ≫ (first projection)`. It lies over `gmPowMap k N` by the
  pullback square.

## Main theorem

`geometricTameKummerCofinality_of_split hpow htriv : GeometricTameKummerCofinalityStatement`,
where, for every algebraically closed `κ`:

- `hpow`: for every finite étale cover `E` of `𝔾_m` tame at `0` and at `∞` there is `N ≥ 1`
  with `ringChar κ ∤ N` such that `gmPowPullback κ N E` is split at `0` and at `∞`;
- `htriv`: every connected finite étale cover `P` of `𝔾_m` split at `0` and at `∞` is trivial,
  in the sense that its structure morphism `P → 𝔾_m` is an isomorphism.

Proof. Part 1 combines `isConnected_gmKummerCover` (module `GmKummerModel`) with
`isTameCoverAt_gmKummerCover` (module `Langlands.Correspondence.Laumon.TameCoverFibres`) at the
ends `0` and `∞`. For part 2, let `E` be connected and tame at both ends, and take `N` from
`hpow`. The fibre of `E` at the point `gmOnePoint κ ≫ gmPowMap κ N` is nonempty, as `E` is
connected. Weil-conjectures's `Scheme.FiniteEtale.pullbackFiberIso` identifies it with the fibre
of `gmPowPullback κ N E` at `gmOnePoint κ`. That point lies in a connected component
`i : P ⟶ gmPowPullback κ N E`, a monomorphism (Mathlib's `fiber_in_connected_component`). The
component `P` is split at both ends (`isSplitCoverAt_of_mono`), hence trivial by `htriv`. So
`nonempty_hom_gmKummerCover_of_isIso` gives a morphism `gmKummerCover κ N hN ⟶ E`. As `E` is
connected, `exists_dvd_iso_gmKummerCover_of_hom` (module
`Langlands.Correspondence.Laumon.KummerQuotients`) gives `d ∣ N` with
`gmKummerCover κ d hd ≅ E`.

## Origin

This is the structure of the argument for the identification of the tame geometric fundamental
group of `𝔾_m` with `lim μ_N` recalled in the page of `TameCovers`. A tame cover becomes
unramified at `0` and `∞` after the Kummer pullback `y ↦ y ^ N` (Abhyankar's lemma). An
unramified cover of `ℙ¹` over an algebraically closed field is trivial. The Galois
correspondence then identifies the covers dominated by a Kummer cover. Here "unramified at an
end" is expressed by `IsSplitCoverAt`: the points of the fibre at the end are defined over the
end field.
