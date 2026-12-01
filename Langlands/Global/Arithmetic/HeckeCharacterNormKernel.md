# Hecke characters whose kernel is the norm image

This module imports `Langlands.Global.HeckeCharacterNormKernel`. Its predicate and lemmas
belong to the namespace `Langlands.Global.HeckeCharacter`.

## Definition

For number fields `F` and `E` with `E` an `F`-algebra and a Hecke character
`η : HeckeCharacter F` (a continuous character `IdeleClasses F →ₜ* ℂˣ`),
`η.HasNormKernel E` states

```
∀ x : IdeleClasses F, η x = 1 ↔ x ∈ Set.range (AdelicFunctoriality.ideleClassNorm (K := F) (L := E))
```

so `η` takes the value `1` exactly on the image of the idele-class norm `C_E → C_F`. This is the
character `η` of Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
Trace Formula* (1989), Chapter III, §4, printed p. 202: a character of `𝔸_F^×` "vanishing
exactly on `F^× N(𝔸_E^×)`", read on idele classes, where "vanishing" means taking the value `1`.

## Results

* `HasNormKernel.isTrivialOnNorm`: a character with norm kernel is trivial on the norm image
  (`IsTrivialOnNorm E`), by the reverse implication of the definition at `x = N(y)`.
* `HasNormKernel.hasFiniteOrder`: a character with norm kernel has finite order, by
  `IsTrivialOnNorm.hasFiniteOrder` of `Langlands.Global.HeckeCharacterFiniteOrder`.
