# Kollár's Lemma 41: the local ambient lift of a smooth morphism

Module `Hironaka.Scheme.Smooth.SmoothAmbientLift`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`exists_smooth_ambient_lift'`: for a smooth morphism h : Y → X, a point y of Y and a closed immersion emb : X → A, there are an open UA of A, an open V ∋ y of Y with h(V) ⊆ emb⁻¹(UA), an affine scheme AY, a smooth surjective hA : AY → UA of some constant relative dimension d, and a closed immersion j : V → AY such that V is the fibre product of emb⁻¹(UA) and AY over UA (an `IsPullback` square of j, the restriction of h, hA and the restriction of emb). No base scheme is involved. `exists_smooth_ambient_lift` is the version over a field k, for A over Spec k: it adds a structure of scheme over k on AY, through hA and A, which is quasi-compact and separated.

`exists_basicOpen_isStandardSmooth_appLE`: for affine opens U of X and V₀ ⊆ h⁻¹(U) containing y, some basic open D(t) ∋ y of V₀ has Γ(X, U) → Γ(Y, D(t)) standard smooth, because a smooth ring map is locally standard smooth. `exists_affine_ambient`: over an affine open UA of A for which Γ(X, emb⁻¹UA) → Γ(Y, V) is standard smooth, the presentation is lifted along the surjection Γ(A, UA) → Γ(X, emb⁻¹UA); the lifted algebra, localized at the lifted Jacobian, gives an affine AY standard smooth of relative dimension equal to the presentation's over UA, with V a closed subscheme. The cartesian square comes from a pushout of rings, is cut down to the open D(Δ) by `CategoryTheory.IsPullback.of_comp_mono_fst`, and is moved to the `resLE` square by `SpecMap_appLE_isoSpec_inv`.

The proof of `exists_smooth_ambient_lift'` chooses an affine UA₀ around emb(h(y)) and an affine V₀ ∋ y, applies the two lemmas, and then replaces UA₀ by the image of AY, which is open since smooth morphisms are open. Then hA is surjective, smoothness and the relative dimension pass to the new hA by base change, and the square over UA is obtained by pasting with the restriction square of emb.

## Watch for

UA is open but need not be affine. The version over k has only `[Field k]` and A over k as hypotheses; h and emb need not be morphisms over k, and AY is affine although that statement does not record it. These are local existence statements; nothing is glued.

## References

[Kol07, Lemma 41].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Smooth/SmoothAmbientLift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
