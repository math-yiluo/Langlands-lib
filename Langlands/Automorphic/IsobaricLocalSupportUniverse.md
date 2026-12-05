# Local supports of isobaric data do not depend on the presentation universe

Module `Langlands.Automorphic.IsobaricLocalSupportUniverse`, namespace `Langlands.Automorphic`.

The relations `CuspidalOperatorRealization.IsoClass.HasPadicLocalComponent` and
`IsobaricData.HasLocalSupercuspidalSupport` (module `Langlands.Automorphic.IsobaricLocalSupport`)
quantify over spectral presentations whose local factors lie in a fixed universe `uP`. This
module shows that, for irreducible local components, the choice of `uP` does not matter.

## Declarations

- `representationEquivComp e f`: an equivalence `e` of representations of a group `G` stays an
  equivalence after precomposition with a homomorphism `f : H →* G`.
- `CuspidalOperatorRealization.IsoClass.HasPadicLocalComponent.changeUniverse`: if an
  irreducible `ρ` is attached at `v` to the class `c` through a presentation with factors in
  `uP`, it is attached through a presentation with factors in any universe `uQ`.
- `IsobaricData.isIrreducible_of_isSupercuspidalSupport`: a representation with a supercuspidal
  support is irreducible (irreducibility is part of `IsCuspidalConstituent`).
- `IsobaricData.HasLocalSupercuspidalSupport.changeUniverse`: a local supercuspidal support of
  isobaric data attached through presentations with factors in `uP` is attached through
  presentations with factors in any universe `uQ`; the enumeration of the constituents, the
  local representations and their supports are unchanged.

## Proof of `HasPadicLocalComponent.changeUniverse`

Let `P` be the presentation of a representative `S` of `c` whose component at `v`, pulled back
along the field identification, is equivalent to `ρ`. Since `ρ` is irreducible, so is that
component (`isIrreducible_iff_of_equiv`, `CuspidalSupport.isIrreducible_comp_mulEquiv_iff`).
`cuspidalAllLocalIrreduciblePresentationExistence` and `CuspidalSpectralPresentation.exists_small`
give a presentation `Q'` of `S` with factors in `uQ` whose components are irreducible at every
finite place. Two irreducible local components of presentations of one realization are
equivalent (`CuspidalSpectralPresentation.nonempty_localComponent_equiv`), so the pulled-back
component of `Q'` at `v` is equivalent to `ρ`.

The change of presentation universe is derived from the presentation comparison and
Flath's tensor-product theorem, as applied in `cuspidalAllLocalIrreduciblePresentationExistence`.
[Irreducible local presentations](CuspidalAllLocalIrreduciblePresentationProof.md),
[comparison of presentations](AssociatedPresentationComparison.md)
