# Hecke characters whose kernel is the norm image

The module `Langlands.Global.HeckeCharacterNormKernel` defines one predicate on Hecke
characters and proves two consequences. It imports only
`Langlands.Global.HeckeCharacterFiniteOrder`, so statements about such characters can use
the predicate without importing any statement about automorphic representations.

## Definition

Let `E/F` be an extension of number fields (`[Algebra F E]`) and let
`η : HeckeCharacter F` be a Hecke character, a continuous homomorphism
`IdeleClasses F →ₜ* ℂˣ`. Then `η.HasNormKernel E` means

`∀ x : IdeleClasses F, η x = 1 ↔ x ∈ Set.range ideleClassNorm`,

where `ideleClassNorm` is `Langlands.Global.AdelicFunctoriality.ideleClassNorm (K := F) (L := E)`,
the norm map `C_E → C_F` on idele classes. So the kernel of `η` is exactly the image of the norm.

This is the character `η` that Arthur and Clozel introduce before Theorem III.4.2, "vanishing
exactly on `F^× N(𝔸_E^×)`" (J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the
Advanced Theory of the Trace Formula*, Annals of Mathematics Studies 120 (1989), Chapter III,
§4, printed p. 202; literature `arthur-clozel-1989-base-change`). A Hecke character already
factors through `C_F = F^× \ 𝔸_F^×`, so the condition on idele classes is their condition on
ideles. Their word "vanishing" means taking the multiplicative value `1`. For `E/F` cyclic, in
Chapter III, Lemma 6.3, printed p. 217, they call such a character a "generating character" of
`F^× N 𝔸_E^× \ 𝔸_F^×`. That quotient is cyclic, so the two descriptions agree.

## Proved consequences

- `HasNormKernel.isTrivialOnNorm`: a character with kernel the norm image is trivial on norms,
  `η.IsTrivialOnNorm E` (defined in `Langlands.Global.HeckeCharacterFiniteOrder`). Each norm
  `ideleClassNorm x` lies in the image, so the backward direction of the defining equivalence
  gives `η (ideleClassNorm x) = 1`.
- `HasNormKernel.hasFiniteOrder`: such a character has finite order. This is
  `IsTrivialOnNorm.hasFiniteOrder` applied to the previous item: a character trivial on norms
  satisfies `η ^ [E : F] = 1` (`IsTrivialOnNorm.pow_finrank_eq_one`).

The existence of a character with kernel the norm image for cyclic `E/F` is the content of
global class field theory. It is stated as the first clause of
`Langlands.Global.HeckeCharacter.CyclicNormKernelCharacterStatement` and is not part of this
module.
