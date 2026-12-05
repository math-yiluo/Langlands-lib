# The local cyclic step at a place with a single place above it

Module `Langlands.Automorphic.Unramified.UniquePlaceCyclicPrimeStep`, namespace
`Langlands.Automorphic.Unramified`. For number fields `F : Type uF` and `E : Type uE` with
`E/F` Galois of prime degree, and a finite place `v` of `F` with a single place `w` of `E`
above it, the module packages the extension of completions `E_w/F_v` as a
`Langlands.Henniart.Numerical.CyclicPrimeStep` in the universe of `F`, together with the
identifications of its base and top with `F_v` and `E_w`. These are the data that clause N′ of
`CyclicStrongBaseChangeSupportStatement` takes.
[Strong base change on support](CyclicStrongBaseChangeSupportStatement.md)

## Completions above a place (section `Completions`)

For finite places `v` of `F` and `w` of `E` with `w` above `v` (fields in independent
universes):

- `rationalPlace_eq_of_liesOver`, `residuePrime_eq_of_liesOver`: `w` and `v` lie over the same
  rational prime. These are the statements `CompletionPadic.rationalPlace_eq` and
  `CompletionPadic.residuePrime_eq` of `Langlands.Global.CompletionPadicTower`, which require
  both fields in one universe, for independent universes.
- `completionMap_comp_padicMap_of_liesOver`: the completion embedding
  `FiniteExtension.completionMap v w : F_v → E_w` commutes with the canonical maps from `ℚ_p`.
- `upperPadicField v w`: the completion `E_w` as a `PadicField` over the residue prime of `v`
  (`CompletionPadic.padicFieldAt`).
- `completionPadicAlgHom v w`: the completion embedding as a map of `ℚ_p`-algebras.
- `small_adicCompletion_liesOver`: `E_w` is `uF`-small, being finite-dimensional over `F_v`
  (Mathlib's `Module.Finite.small`).
- `upperPadicFieldSmall v w`: the `PadicField` in `Type uF` whose carrier is
  `Shrink.{uF} E_w`, with the field and `ℚ_p`-algebra structures transported from `E_w`
  (Mathlib's `Shrink` instances).
- `upperPadicFieldSmallEquiv v w`: the `ℚ_p`-algebra isomorphism of that copy with `E_w`
  (`Shrink.algEquiv`).
- `upperPadicFieldSmallEmbedding v w`: the composite `F_v → E_w → Shrink E_w`, and
  `upperPadicFieldSmallEquiv_embedding`: applying the identification after it gives the
  completion map.
- `upperPadicFieldSmallBaseEquiv v w`: the same identification as an isomorphism of
  `F_v`-algebras, for the completion algebra on `E_w` and the algebra of the embedding on the
  copy.

## The step (section `Step`)

Assume `[IsGalois F E]`, let `w : FinitePlacesAbove E v` with `hw : ∀ w', w' = w`, and
`hprime : (Module.finrank F E).Prime`.

- `uniquePlaceCyclicPrimeStep w hw hprime : CyclicPrimeStep.{uF} (residuePrime v)` has base
  `CompletionPadic.padicField v`, top `upperPadicFieldSmall v w`, and embedding
  `upperPadicFieldSmallEmbedding v w`. The extension is Galois because `E_w/F_v` is
  (`isGalois_adicCompletion`), transported along `upperPadicFieldSmallBaseEquiv`
  (`IsGalois.of_algEquiv`). Its Galois group has order `[E_w : F_v]`
  (`IsGalois.card_aut_eq_finrank`), which equals `[E : F]` because `w` is the only place above
  `v` (`localDegree_eq_global_of_unique`), a prime.
- `uniquePlaceCyclicPrimeStep_base`: the base is `padicField v`, by definition.
- `uniquePlaceCyclicPrimeStep_degree`: `Module.finrank F E` is the degree of the step.
- `uniquePlaceCyclicPrimeStepTopEquiv`: the `ℚ_p`-algebra isomorphism of the top with
  `padicFieldAt w (residuePrime_eq_of_liesOver v w)`, that is, with `E_w`.
- `uniquePlaceCyclicPrimeStepTopEquiv_embedding`: this isomorphism applied after the embedding
  of the step is the completion map `F_v → E_w`. With the identity on the base, this is the
  compatibility square required by clause N′.

The prime-order field of `CyclicPrimeStep` provides cyclicity by `isCyclic_of_prime_card`.

## Provenance

The proof uses `isGalois_adicCompletion` for the extension of completions and
`localDegree_eq_global_of_unique` to identify its degree with `[E : F]`. The latter
specializes the sum of ramification indices times residue degrees to the single place `w`.
[Galois comparison at a unique finite place](../../Global/AdelicFunctoriality/UniquePlaceCompletion.md)

The tower compatibility of the maps from `ℚ_p` follows from the construction of the
completion maps. The field transport along `Shrink.algEquiv` supplies base and top in the
same universe, as required by `CyclicPrimeStep`.
[Canonical p-adic completions in number-field towers](../../Global/CompletionPadicTower.md)
