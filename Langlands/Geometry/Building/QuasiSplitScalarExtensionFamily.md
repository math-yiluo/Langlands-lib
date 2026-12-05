# Scalar extension of the building of a quasi-split group to every finite separable extension

Let `k` carry a surjective discrete valuation `v` with Henselian valuation
ring, let `G` be a quasi-split group over `k` with building data `B`, and let
`Z : TorusCentralizerTorusData B.i` be a torus representing the centralizer of
the maximal split torus of `B`.

* `SplittingTower Z ℓ` bundles a finite Galois extension `K/k` containing `ℓ`
  (`Algebra ℓ K` with `IsScalarTower k ℓ K`) that splits the torus of `Z`.
* `nonempty_splittingTower`: such a tower exists for every finite separable
  `ℓ/k`. The torus of `Z` splits over a finite Galois extension `K₀` by
  `torusFiniteGaloisSplitting`. A finite Galois `K` containing `ℓ` and `K₀`
  comes from `Langlands.FieldTheory.exists_finiteGalois_containing`, and the
  torus still splits over `K` by `IsSplitTorus.baseChange_fieldTower`.
* `quasiSplitScalarExtensions hv hH Z hG` is a `FiniteSeparableBuildingExtensions B`,
  that is, a `FiniteSeparableBuildingExtension B ℓ` for every finite separable
  `ℓ/k`. For each `ℓ` it chooses a splitting tower `K`, the Galois-compatible
  pinning of `Z` over `K` (`TorusCentralizerTorusData.galoisCompatiblePinningData`
  with `rootDatumExistence`), and building data over `ℓ` on the split part of
  the torus (`nonempty_splitPartBuildingData`). It then applies
  `quasiSplitFiniteSeparableExtension`.

Each member is an injective map of reduced buildings, equivariant for
`rationalExtend k ℓ G`, with the integer-normalized valuation of `ℓ` and its
ramification index. By `quasiSplitFiniteSeparableExtension_apartmentMap` it
sends the apartment of `B` into the apartment of the chosen building data over
`ℓ`. The family depends on the choices made. This module does not prove that
it is independent of them.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, §7.9.2, defines the
embedding of buildings for every finite extension of the base field of a
quasi-split group. Definition 7.11.1(2) quantifies over the finite separable
extensions. This family supplies an embedding for every such extension in the
form required by `IntegerValuationBuildingData.IsAbsolutelySpecial`.
