# Base change of the relative Lie kernel presheaf

For a group scheme `G` over `S`, `relativeKernelPresheaf G` assigns to a test
`T` over `S` the maps `T[ε] → G` over `S` which restrict to the identity
along the zero section. `ULift` places these sets in the universe used by
`schemeYoneda`. The map `relativeKernelMap` precomposes with the product
of a test morphism and the identity of `dualSpec`. The product formulas
for identities and composites and the naturality of the zero section make
this a presheaf.

`RelativeVector.yonedaIso` gives its representing isomorphism from a
relative Lie model. Conversely `RelativeVector.ofYonedaIso` takes a
representation by an affine object of the slice and uses
`RelativeVector.ofPoints` to equip it with the action by conjugation.

For any `b` from `U` to `S`, `relativeKernelBaseChangeIso G b` identifies
the kernel presheaf of the pulled-back group with the restriction of the
original presheaf along composition with `b`. Its component before lifting
universes is `relativeKernelBaseChangeEquiv`. Apply the multiplicative
bijection `GroupScheme.baseChangePointsEquiv` on the thickening.
`infinitesimalOverIso` rebrackets the structure map to `S` by the identity
on underlying schemes. Precomposition with the zero section commutes with
this comparison. The bijection on the unthickened scheme detects equality
to the identity, so the comparison restricts to a bijection on the kernels.
`relativeKernelBaseChangeEquiv_left` identifies its underlying map with
postcomposition by the first pullback projection. Associativity of composition
then gives naturality on tests.

## Origin

These constructions are derived from the actual identity kernel defined in
`Langlands.GroupScheme.Lie.RelativeVector` and the pullback point adjunction
of `Langlands.AbelianScheme.KernelBaseChange`. They provide the restriction
maps for studying the relative Lie scheme and its conjugation action, as
motivated by Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS 111 (2010), §1.1 pp. 8–9, §1.3.3 p. 11 and §2.1 p. 29.
