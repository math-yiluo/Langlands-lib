# Pullback of the Artin–Schreier sequence

Let `g : X ⟶ Y` be a morphism of schemes and `p` a prime with `p = 0` in `Γ(Y, 𝒪)` and in
`Γ(X, 𝒪)`. This module compares the Artin–Schreier sequences
`0 → Ker ℘ → 𝔾_a → 𝔾_a → 0` of `Y` and `X` along the pullback `g^*` of étale sheaves of abelian
groups. Here `℘(x) = xᵖ − x`, as in weil-conjectures's
`AlgebraicGeometry.Scheme.artinSchreierSequence`. The main result is that the connecting maps
of the two long exact cohomology sequences commute with pullback:

```
  H⁰(Y, 𝔾_a) ──δ──▶ H¹(Y, Ker ℘) ≅ H¹(Y, ℤ/p)
     │                                │ constantZModPullback p g 1
     ▼                                ▼
  H⁰(X, 𝔾_a) ──δ──▶ H¹(X, Ker ℘) ≅ H¹(X, ℤ/p)
```

The left map is `Etale.cohomologyMap g` followed by the comparison
`Scheme.upperStarGaSheafToGaSheaf g : g^* 𝔾_a ⟶ 𝔾_a`, and on global sections it is `g.appTop`.
The module
[`ArtinSchreierComparisonProof`](ArtinSchreierComparisonProof.md) uses this square for `Spec` of a
ring map to prove the naturality clause of `AffineArtinSchreierCohomologyStatement`
[(statement)](ArtinSchreierComparison.md). This is the Artin–Schreier analogue of
weil-conjectures's `AlgebraicGeometry.Scheme.sheafH_map_cohomologyMap_kummerδ₀`
(`WeilConjectures/AlgebraicGeometry/Sites/KummerNaturality.lean`), which proves the same
compatibility for the Kummer sequence.

## Constant sheaves

`upperStar_map_constantSheafAdj_homEquiv_symm_comp`: let `G` be a sheaf on `Y_ét`, `G'` a sheaf
on `X_ét`, `γ : G ⟶ g_* G'`, and `ψ : M ⟶ G(Y)` a map from an abelian group, read as a map
`const M ⟶ G` through the constant-sheaf adjunction `constantSheafAdj`. Then `g^*` of that map,
followed by the transpose `g^* G ⟶ G'` of `γ`, equals
`Scheme.upperStarConstantSheafIso g : g^* const M ≅ const M` followed by the map `const M ⟶ G'` of
`M ⟶ G(Y) ⟶ (g_* G')(Y) = G'(X)`. The last identification is
`Etale.lowerStarCompSheafSectionsTerminalIso`.

The proof compares transposes along the composite adjunction `const ⊣ sections`, `g^* ⊣ g_*`
whose right adjoint is identified with sections over the terminal object of `X_ét`. Since
`upperStarConstantSheafIso` is defined by `leftAdjointUniq`, Mathlib's
`Adjunction.homEquiv_leftAdjointUniq_hom_app` computes the transpose of its components, and the
identity reduces to naturality of the adjunction bijections. weil-conjectures proves this for
`G = 𝔾ₘ` and `G' = 𝔾ₘ` as `AlgebraicGeometry.Scheme.upperStar_map_constantSheafAdj_homEquiv_symm_comp`
in `WeilConjectures/AlgebraicGeometry/Sites/GmConstantSheaf.lean`, commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`. The proof here is adapted from that one, which is
released under the Apache 2.0 licence. The Lean file states the adaptation and the change in its
header.

## The morphism of Artin–Schreier sequences

- `gaArtinSchreier_comp_gaSheafToLowerStarGaSheaf`: `℘` commutes with
  `Scheme.gaSheafToLowerStarGaSheaf g : 𝔾_a ⟶ g_* 𝔾_a`. On an étale `V → Y` the latter is
  pullback of functions along `V ×_Y X → V`, a ring map, which preserves `xᵖ − x`.
- `upperStar_map_gaArtinSchreier_comp_upperStarGaSheafToGaSheaf`: `℘` commutes with the
  comparison `g^* 𝔾_a ⟶ 𝔾_a`, the transpose of `𝔾_a ⟶ g_* 𝔾_a`. This is the previous identity
  under the adjunction `g^* ⊣ g_*`.
- `upperStarKernelGaArtinSchreierToKernel` is the induced map `g^*(Ker ℘_Y) ⟶ Ker ℘_X`, and
  `upperStarKernelGaArtinSchreierToKernel_ι` its compatibility with the inclusions.
- `artinSchreierSequenceUpperStarMap` is the morphism of short complexes from `g^*` of the
  Artin–Schreier sequence of `Y` to that of `X`, given by these maps.

## The identification `ℤ/p ≅ Ker ℘`

- `constantSheafAdj_homEquiv_constantZModToGaSheaf_apply`: the inclusion
  `Scheme.constantZModToGaSheaf : ℤ/p ⟶ 𝔾_a`, transposed along the constant-sheaf adjunction,
  sends `a` to the image of `a` under the unique ring map `ℤ/p → Γ(T, 𝒪)` on the terminal étale
  scheme `T`. It follows from weil-conjectures's `toSheafify_constantZModToGaSheaf` and
  `zmodToGaPresheaf_app_apply`.
- `upperStar_map_constantZModToGaSheaf_comp`: `g^*` of the inclusion `ℤ/p ⟶ 𝔾_a` of `Y`,
  followed by `g^* 𝔾_a ⟶ 𝔾_a`, is the inclusion `ℤ/p ⟶ 𝔾_a` of `X` through
  `g^*(ℤ/p) ≅ ℤ/p`. By the constant-sheaf lemma above both sides are determined by maps
  `ℤ/p → Γ(T, 𝒪)`. Both maps are ring homomorphisms, and there is only one ring homomorphism out
  of `ZMod p`.
- `constantZModIsoKernelGaArtinSchreier_hom_comp_ι`: the inclusion `ℤ/p ⟶ 𝔾_a` factors as
  weil-conjectures's `constantZModIsoKernelGaArtinSchreier : ℤ/p ≅ Ker ℘` followed by
  `Ker ℘ ⟶ 𝔾_a`.
- `upperStar_map_constantZModIsoKernel_inv_comp`: the inverses of these isomorphisms on `Y` and
  `X` are compatible with `g^*(ℤ/p) ≅ ℤ/p` and `g^*(Ker ℘_Y) ⟶ Ker ℘_X`. Both sides are checked
  after composing with the monomorphism `Ker ℘_X ⟶ 𝔾_a`, where the previous two items apply.

## The square of connecting maps

`constantZModPullback_map_δSucc` states the square above for a class
`s ∈ H⁰(Y, 𝔾_a)`. `constantZModPullback p g 1` is `Etale.cohomologyMap g` followed by
`g^*(ℤ/p) ≅ ℤ/p`. weil-conjectures's `Etale.cohomologyMap_map` moves the map induced by
`(ℤ/p ≅ Ker ℘)⁻¹` past `Etale.cohomologyMap`. The compatibility of the isomorphisms `ℤ/p ≅ Ker ℘`
then reduces the left side to the image of `Etale.cohomologyMap g (δ s)` under
`g^*(Ker ℘_Y) ⟶ Ker ℘_X`. Two lemmas finish the proof. `Etale.cohomologyMap_δSucc` from
`WeilConjectures/SixFunctors/Etale/UpperLowerStar/CohomologyMapDelta.lean` says that pullback of
cohomology commutes with the connecting map of the pulled-back sequence. `Sheaf.H.map_δSucc`
says that connecting maps are natural for the morphism `artinSchreierSequenceUpperStarMap` of
short exact sequences.

## Global sections

- `etaleTop X` is the object `𝟙 : X ⟶ X` of the small étale site, the object of
  weil-conjectures's terminal-object witness `Scheme.isTerminalEtale X`.
- `appTop_appTop_pullback_fst`: for a section `φ` of the second projection `Y ×_Y X ⟶ X` of the
  pullback of `𝟙 Y` along `g`, pulling functions back along the first projection and then along
  `φ` is `g.appTop`.
- `equiv₀_map_upperStarGaSheafToGaSheaf_cohomologyMap`: under `Sheaf.H.equiv₀` at
  `Scheme.isTerminalEtale`, the map `H⁰(Y, 𝔾_a) → H⁰(X, 𝔾_a)` given by `Etale.cohomologyMap g`
  and the comparison `g^* 𝔾_a ⟶ 𝔾_a` is `g.appTop : Γ(Y, 𝒪) → Γ(X, 𝒪)`. weil-conjectures's
  `Etale.equiv₀_map_cohomologyMap` (`WeilConjectures/AlgebraicGeometry/Sites/TorsorPullback.lean`)
  computes the map on sections over the terminal objects. It is restriction along
  `𝔾_a ⟶ g_* 𝔾_a` followed by restriction along a morphism `X ⟶ Y ×_Y X` over `X`, and the
  previous item identifies this with `g.appTop`.

## Dependencies

The module imports `Langlands.MathlibBase`, the statement module
`Langlands.Correspondence.Laumon.ArtinSchreierComparison` (for `constantZModPullback`) and three
modules of weil-conjectures: `WeilConjectures.AlgebraicGeometry.Sites.TorsorPullback`,
`WeilConjectures.AlgebraicGeometry.Sites.GaGmLowerStar` and
`WeilConjectures.SixFunctors.Etale.UpperLowerStar.CohomologyMapDelta`. Under `#print axioms`, the
theorem `affineArtinSchreierCohomology` of `ArtinSchreierComparisonProof`, which uses every
result of this module, depends only on `propext`, `Classical.choice` and `Quot.sound`.
