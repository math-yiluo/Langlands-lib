# The local Fourier kernel under an extension of the constants

Module `Langlands.Correspondence.Laumon.LocalFourierKernelConstantExtension`, namespace
`Langlands.Henniart.Laumon`. It imports
`Langlands.Correspondence.Laumon.LocalFourierConstantExtensionGeometry` (the map of products
`localFourierProductExtension`, its restrictions `LocalFourierPhase.extensionMap` and their
Cartesian squares). From the Library it also imports `DerivedOpenExtensionPullback`
(`derivedOpenExtensionPullbackIso`, base change of extension by zero),
`ArtinSchreierTraceBaseChange` (`artinSchreierTraceBaseChangeIso`),
`ArtinSchreierFunctionBaseChange` (`nonempty_artinSchreierSheafOfIsoOfLineChange`),
`EndTraitBoundary` and `FourierRanks`. From the `weil-conjectures` package it imports
`WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierPullback`, which gives the pullback of an
Artin–Schreier sheaf along a map of schemes over `Spec k`
(`nonempty_iso_condensedArtinSchreierSheafOf_derivedPullback`).

Let `k → k₁` be an extension of finite fields, `ℓ` a prime different from the characteristics,
and `ψ` a character of `k`. The local Fourier kernel of a phase `φ` and a complex `C` on the
punctured source trait `η` is
`localFourierKernel ℓ ψ φ C = j_!(a^* jη_! C ⊗ q^* Lψ(xx'))`. Here `jη : η → T` is the
inclusion, `j : U_φ → T ×_k T'` the open of the phase, `a` its map to the source trait and
`q : U_φ → A × A'` its coordinates (`LocalFourier`). The module proves that this construction
commutes with the extension of the constants, with `ψ` replaced by `ψ ∘ Tr_{k₁/k}`
(`traceCharacter k ψ k₁`). This is the kernel part of the base change of local Fourier
transformations in Laumon (1987), (2.5.2), p. 165.

## The Fourier kernel on the plane

- `fourierPlaneBaseChange_appTop_stdPairing`: the change of constants of the plane pulls the
  pairing `xx'` over `k` back to the pairing over `k₁`. The coordinates of the line pull back to
  the coordinates, and the two projections commute with the change of constants
  (`fourierPlaneBaseChange_fst'`, `fourierPlaneBaseChange_snd'`).
- `planeFibreProduct K`, `planeFibreProductOver K` and `planeFibreProductOverBase k k₁`: the
  plane `A ×_K A` as a fibre product over `Spec K` through its first projection, and the plane
  over `k₁` regarded as a scheme over `Spec k`.
- `nonempty_fourierKernel_pullback_pairing`: the pullback of the Fourier kernel `Lψ(xx')` over
  `k` to the plane over `k₁` is the Artin–Schreier sheaf of `ψ` and of the pairing over `k₁`, with
  the plane over `k₁` regarded over `k`. The change of constants of the plane is a map over
  `Spec k`, so `nonempty_iso_condensedArtinSchreierSheafOf_derivedPullback` applies, and the
  pairing pulls back to the pairing.
- `nonempty_fourierKernel_extension`: the pullback of `Lψ(xx')` along the change of constants of
  the plane is `L_{ψ ∘ Tr}(xx')` over `k₁`. The Artin–Schreier sheaf of `ψ` over `k`, of a
  function on a scheme over `k₁`, is the Artin–Schreier sheaf of `ψ ∘ Tr` over `k₁`
  (`nonempty_artinSchreierSheafOfIsoOfLineChange` with the comparison of characters
  `artinSchreierTraceBaseChangeIso`).

The module `FourierFiniteBaseChange` proves the same comparison of plane kernels in private
lemmas, stated through `schemeUpperStar`. The statements here are public and use the derived
pullback along `fourierPlaneBaseChange k k₁` directly.

## Kernels of extension by zero

- `nonempty_openExtensionKernel_pullback`, for an arbitrary commutative coefficient ring `Λ`:
  let `j : U → X` and `jη : N → T` be open immersions, `a : U → T` and `q : U → P` maps, and
  `G : X₁ → X` a map whose restriction `E : U₁ → U` to the open gives a Cartesian square with `j`
  and `j₁`. Let `r : T₁ → T` be a map whose restriction `rη : N₁ → N` gives a Cartesian square
  with `jη` and `jη₁`. The open immersions `j₁` and `jη₁` are assumed quasi-compact. Suppose
  `a₁ ≫ r = E ≫ a` and `q₁ ≫ m = E ≫ q`. Then for complexes `C₁` isomorphic to `rη^* C` and
  `W₁` isomorphic to `m^* W`, the pullback along `G` of
  `j_!(a^* jη_! C ⊗ q^* W)` is isomorphic to `j₁_!(a₁^* jη₁_! C₁ ⊗ q₁^* W₁)`. The isomorphism is
  the base change of extension by zero (`derivedOpenExtensionPullbackIso`) for both open
  immersions, the monoidal structure of `E^*`, and the comparisons of pullbacks along the
  commuting squares.

## The local Fourier kernel

- `quasiCompact_localFourierPhaseInclusion`: the inclusions `U_φ → T ×_k T'` are quasi-compact.
- `nonempty_localFourierKernel_extension`: if `C₁` is isomorphic to the pullback of `C` along
  the map of punctured end traits `Spec (endFieldMap k k₁)`, then the pullback of
  `localFourierKernel ℓ ψ φ C` along `localFourierProductExtension k k₁` is isomorphic to
  `localFourierKernel ℓ (traceCharacter k ψ k₁) φ C₁`. This is
  `nonempty_openExtensionKernel_pullback` applied to the Cartesian squares
  `LocalFourierPhase.isPullback_extensionMap` and `isPullback_puncturedEndToTrait`, the
  compatibilities `LocalFourierPhase.extensionMap_source` and
  `LocalFourierPhase.planeMap_extension`, and `nonempty_fourierKernel_extension`.
