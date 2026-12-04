# Properties of lisse lifts of the local Fourier transforms

Module `Langlands.Correspondence.Laumon.LocalFourierLisseLiftProperties`.

The module `LocalFourierInverse` phrases Laumon's local Fourier transforms on lisse sheaves
through lisse lifts: `IsLocalFourierLisseLift ψ φ S I F` says that a functor `F` to arithmetic
lisse sheaves on a punctured end realizes the phase `φ` on the inputs `I`, through linear
identifications of the monodromy of `F X` with the raw stalk `localFourierStalk` of `I X` that
intertwine the arithmetic action maps of the compatible system `S`
(`IsLocalFourierStalkIdentification`) and are natural for the stalk maps of `S`. This module
records the formal properties of lifts. The underlying transforms are Laumon's
`F^(0,∞')`, `F^(∞,0')` and `F^(∞,∞')` (Laumon 1987, Définition (2.4.2.3), p. 163).
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

## Identifications

- `IsLocalFourierStalkIdentification.equiv`: two representations `W₁`, `W₂` of a group, each
  identified with the same stalk compatibly with the same action maps, are equivalent through
  `θ₂⁻¹ ∘ θ₁`; `IsLocalFourierStalkIdentification.apply_equiv` evaluates it.
- `IsLocalFourierStalkIdentification.trans_equiv`: an identification precomposed with an
  equivalence of representations is an identification.

## Lifts

- `IsLocalFourierLisseLift.comp`: a lift `F` on inputs `I` restricts along any functor `J` to a
  lift `J ⋙ F` on the inputs `J ⋙ I`.
- `IsLocalFourierLisseLift.ofIso`: a functor naturally isomorphic to a lift is a lift. The new
  identification at `X` is the old one precomposed with the stalk map of the inverse of the
  isomorphism at `X` (`fieldMonodromyEquivOfIso`); naturality uses the naturality of the
  isomorphism and functoriality of stalk maps.
- `IsLocalFourierLisseLift.objIso` and `IsLocalFourierLisseLift.objIso_apply`: two lisse sheaves
  whose monodromies are identified with the same stalk compatibly with the same action maps are
  isomorphic, through the isomorphism with stalk map `θ₂⁻¹ ∘ θ₁` (`fieldLisseIsoOfEquiv` of the
  module `FieldLisseMorphisms`, which uses that field monodromy is full and faithful).
- `IsLocalFourierLisseLift.nonempty_iso`: **two lifts of the same phase on the same inputs are
  naturally isomorphic.** The components are the isomorphisms `objIso`; naturality holds on
  stalks, where both sides become the stalk map of the system after the identifications, and
  stalk maps determine morphisms (`fieldLisseHom_ext`).
- `IsLocalFourierLisseLift.nonempty_iso_of_eq`: the same, for two equal input functors.

Together with the definitions of the module `LocalFourierInverse`, these results say that a lift
is determined up to natural isomorphism by the phase, the system and the inputs, so that
the lifts appearing in different statements of that module can be compared.
