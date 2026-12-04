# Lisse lifts along isomorphisms of inputs

Module `Langlands.Correspondence.Laumon.LocalFourierLisseLiftInputs`, namespace
`Langlands.Henniart.Laumon`.

A functor `F` lifts a local Fourier phase `φ` on the inputs `I` (`IsLocalFourierLisseLift`,
module `LocalFourierInverse`) when there are linear isomorphisms `θ X` from the arithmetic
monodromy of `F X` to the local Fourier stalk of `I X`. They must intertwine the arithmetic
Galois actions given by a compatible system `S`, and be natural for the stalk maps of `S` along
the morphisms `I g`. This module proves that the property depends on the inputs `I` only up to
natural isomorphism. The result is internal to the Library. It is the formal step that lets one
replace the inputs of a lift by isomorphic ones, for instance `F|η` by `W` when `F` is a
canonical extension of `W` with `F|η ≅ W`.

## Declarations

- `map_hom_map_hom_apply`: for a functor `Φ` between categories of modules and composable maps
  `a`, `b`, applying `Φ.map a` and then `Φ.map b` to an element is applying `Φ.map (a ≫ b)`.
- `localFourierStalkIso ℓ ψ φ S a`: for an isomorphism `a : V ≅ V'` of lisse sheaves on a
  punctured end, the isomorphism of local Fourier stalks of the degree-zero inputs of `V` and
  `V'`. Its forward and inverse maps are the stalk maps `localFourierStalkMap ℓ ψ φ S` of the
  input maps of `a.hom` and `a.inv`. They are inverse to each other by `localFourierStalkMap_comp`
  and `localFourierStalkMap_id` (module `LocalFourierLisseLift`) and the corresponding identities
  for `localFourierLisseInputMap`.
- `localFourierStalkIso_hom`: its forward map is the stalk map of `a.hom` (by definition).
- `IsLocalFourierLisseLift.ofInputIso`: if `F` lifts `φ` on the inputs `I` for the system `S`,
  and `α : I ≅ I'`, then `F` lifts `φ` on the inputs `I'` for the same system.

## Proof of `IsLocalFourierLisseLift.ofInputIso`

Let `θ` be the identifications of the lift on the inputs `I`, and `s X` the stalk isomorphism
`localFourierStalkIso ℓ ψ φ S (α.app X)`. The identification at `X` for the inputs `I'` is `θ X`
followed by `s X`, regarded as a linear equivalence after restriction of scalars
(`localFourierStalkScalars`).

- Equivariance: `θ X` intertwines the actions for the input `I X`, and the stalk map of
  `α.hom.app X` intertwines the arithmetic actions on the two stalks
  (`localFourierStalkAction_comp_stalkMap`, module `LocalFourierLisseLift`).
- Naturality: for `g : X ⟶ Y`, the stalk maps of `I g` and `I' g` satisfy
  `stalkMap (I g) ≫ (s Y).hom = (s X).hom ≫ stalkMap (I' g)`. This follows from the naturality
  of `α.hom` and the compatibility of stalk maps with composition. The required identity is then
  a chain of equalities: the naturality of `θ` for the inputs `I`, `map_hom_map_hom_apply`, the
  previous square, and `map_hom_map_hom_apply` again. Each step is applied with `congrArg`,
  without rewriting inside the stalk terms.
