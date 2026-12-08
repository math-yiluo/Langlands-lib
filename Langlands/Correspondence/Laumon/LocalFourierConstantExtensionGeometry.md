# The local Fourier product under an extension of the constants

Module `Langlands.Correspondence.Laumon.LocalFourierConstantExtensionGeometry`, namespace
`Langlands.Henniart.Laumon`. It imports `Langlands.Correspondence.Laumon.EndRingConstantExtension`
(the Cartesian square `endTrait_isPullback` of end traits) and
`Langlands.Correspondence.Laumon.EndConstantExtensionModel` (the map of strict charts
`strictChartExtensionMap` and its special fibre `strictChartSpecialExtensionMap`). From the
Library it also imports `LocalFourier` (the product `T ×_k T'`, its phases and their
coordinates), `FourierEndChartPullbacks`, `FourierFiniteBaseChange` (the change of constants
`fourierPlaneBaseChange` of the plane) and `InfinityMonodromyBaseChange`
(`puncturedEndToLine_comp_fourierLineBaseChange`).

Let `k → k₁` be an extension of fields. The coefficientwise maps `endRingMap k k₁` and
`endFieldMap k k₁` of end rings and end fields induce maps of end traits and of punctured end
traits over the map `Spec k₁ → Spec k`. This module collects the geometry of these maps on the
product `T ×_k T'` of the source and target end traits, on the opens `U_φ` of the phases of the
local Fourier transforms and on the affine plane. It is used for the base change of local Fourier
transformations by an extension of the constants in Laumon (1987), (2.5.2), p. 165. That base
change compares the local Fourier stalks over `k₁` with those over `k`. The Cartesian squares
below let the kernel and the nearby cycles over `k₁` be computed as pullbacks of those over `k`.

## A Cartesian square of fibre products

- `isPullback_pullbackMap_of_isPullback`: let `f₁ : X₁ → T₁`, `c₁ : E₁ → T₁`, `f : X → T` and
  `c : E → T` be maps of schemes, with maps `g : X₁ → X`, `t : T₁ → T` and `cη : E₁ → E` that
  commute with them. If the square of `cη`, `c₁`, `c` and `t` is Cartesian, then so is the
  square of the induced map `X₁ ×_{T₁} E₁ → X ×_T E` with the first projections and `g`. The
  outer rectangle is the paste of two Cartesian squares; the left square follows by
  `IsPullback.of_right`.

## The product of end traits

- `endTraitBase_extension`: the map of end traits lies over `Spec k₁ → Spec k`.
- `localFourierProductExtension k k₁ : T₁ ×_{k₁} T₁' ⟶ T ×_k T'` is the map of products
  induced by the map of end traits on both factors.
  `localFourierProductExtension_chart` and `localFourierProductExtension_source` give its
  composites with the two projections.
- `isPullback_localFourierProductExtension`: for finite fields, the square of
  `localFourierProductExtension` with the charts `T₁ ×_{k₁} T₁' → T₁'` and `T ×_k T' → T'` and
  the map of end traits is Cartesian. The square defining the product over `k₁`, pasted with
  the Cartesian square `endTrait_isPullback` (the end trait over `k₁` is the base change of the
  end trait over `k`), gives a Cartesian rectangle. Its right part is the square defining the
  product over `k`, so `IsPullback.of_right` gives the square.
- `endClosedPoint_extension` and `localFourierClosedPoint_extension`: the map of end traits and
  `localFourierProductExtension` carry the rational closed points over `k₁` to those over `k`,
  through `Spec k₁ → Spec k`.

## Strict special fibres and Galois automorphisms

Let `f : X → Spec (endRing k)` and `f₁ : X₁ → Spec (endRing k₁)` be charts with a map
`g : X₁ → X` over the map of end traits.

- `strictResidueBase_extension`: the map of strict residue rings `strictResidueMap k k₁` is
  compatible with the structure maps from `k` and `k₁`.
- `rationalStrictChartPoint_extension`: if rational points `x₀` of `X` and `x₀₁` of `X₁` over the
  closed points correspond under `g`, then the map of strict special fibres
  `strictChartSpecialExtensionMap g hg` carries the lift `rationalStrictChartPoint x₀₁ hx₀₁` to
  the lift of `x₀`, through the map of strict residue rings. The proof compares the components
  of the iterated fibre products.
- `strictResidueGalois_extension`: if `endClosureMap k k₁` carries `σ` to `σ₁`, then the actions
  of `σ` and `σ₁` on the strict residue rings commute with `strictResidueMap k k₁`, on spectra.

## Punctured end traits and the phases

- `puncturedEndToTrait_extension` and `isPullback_puncturedEndToTrait`: the punctured end trait
  over `k₁` is the base change of the punctured end trait over `k` along the map of end traits.
  Both are localizations away from the uniformizer, which `endRingMap` preserves
  (`endRingMap_endUniformizer`). The square of spectra comes from the pushout of rings
  `CommRingCat.isPushout_of_isLocalization`.
- `bothPunctured_extension`: the map `T₁ × η₁' → T × η'` of the opens on which the target
  uniformizer is invertible lies over the map of source traits.
- `LocalFourierPhase.extensionMap k k₁ φ : U_φ,₁ ⟶ U_φ` is the restriction of
  `localFourierProductExtension` to the opens of the phase `φ`, defined by cases as an induced
  map of fibre products.
- `LocalFourierPhase.isPullback_extensionMap`: for finite fields, the square of
  `φ.extensionMap k k₁` with the inclusions of `U_φ,₁` and `U_φ` and
  `localFourierProductExtension` is Cartesian. Each case is `isPullback_pullbackMap_of_isPullback`
  applied to `isPullback_puncturedEndToTrait`; the phase `(∞,∞')` pastes two such squares.
- `LocalFourierPhase.extensionMap_inclusion` and `LocalFourierPhase.extensionMap_source`: the
  restriction commutes with the inclusions and lies over the map of source traits. The lemmas
  `LocalFourierPhase.extensionMap_zeroInfinity_fst` to
  `LocalFourierPhase.extensionMap_infinityInfinity_snd` give its components on the fibre
  products.

## The coordinates of the phases

- `endTraitToChart_extension` and `puncturedEndToLine_extension`: the chart maps of end traits
  and of punctured end traits into the affine line commute with the change of constants
  `lineBaseChange k k₁` of the line. The second restates
  `puncturedEndToLine_comp_fourierLineBaseChange` with this map of affine lines.
- `fourierPlaneBaseChange_fst'` and `fourierPlaneBaseChange_snd'`: the change of constants of the
  plane commutes with the two projections to the line.
- `comp_comp_eq_of_components` and `affinePlane_hom_ext`: a component of a square of maps into
  products follows from the components of its sides, and maps into the affine plane agree when
  both components agree.
- `LocalFourierPhase.planeMap_zeroInfinity_fst` to `LocalFourierPhase.planeMap_infinityInfinity_snd`:
  the two components of the coordinates `φ.planeMap k : U_φ → A × A'` of each phase.
- `LocalFourierPhase.planeMap_extension`: the coordinates of a phase over `k₁`, followed by
  `fourierPlaneBaseChange k k₁`, are `φ.extensionMap k k₁` followed by the coordinates over `k`.
  Each case is checked on the two components with the lemmas above.
