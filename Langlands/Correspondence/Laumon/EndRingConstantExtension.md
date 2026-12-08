# The end ring under a finite extension of the constants

Module `Langlands.Correspondence.Laumon.EndRingConstantExtension`, namespace
`Langlands.Henniart.Laumon`; it imports `Langlands.Correspondence.Laumon.EndConstantExtensionMaps`.

For finite fields `k ⊆ k₁` the end ring `endRing k₁` is the base change `endRing k ⊗_k k₁`
(`endRing_isPushout`). Here `endRing k` is the ring of power series over `k` that are
separable over `k(t)`. Geometrically, the end trait over `k₁` is the base change of the end
trait over `k` (`endTrait_isPullback`). Laumon (1987), (2.5.2), p. 165, states that the local
Fourier transformations commute with base change `k → k₁`, along the canonical projections
`η ⊗_k k₁ → η` and `η' ⊗_k k₁ → η'`. In the Library, the
Cartesian square of the products of end traits (`isPullback_localFourierProductExtension` in
`LocalFourierConstantExtensionGeometry`) is deduced from `endTrait_isPullback`.

A power series over `k₁` has coordinates over `k` with respect to a basis of `k₁` over `k`.
The proof shows that these coordinates of an element of `endRing k₁` are separable over `k(t)`.
It uses the basis dual to a fixed basis for the trace form, so that coordinates are
coefficientwise traces, and the trace of a separable series is separable.

## Descent of separability and traces

- `laurentSeriesMap_C`, `algebraMap_ratFunc_C`: the base change of Laurent series and the
  inclusion of rational functions on constants.
- `mem_endField_of_laurentSeriesMap_mem`: for a separable extension `k → k₁`, a Laurent series
  over `k` whose coefficientwise image is separable over `k₁(t)` is separable over `k(t)`. Let
  `E` be the separable closure of `k(t)` in `k₁((t))`. The constants of `k₁` and `t` lie in `E`,
  so `E` contains `k₁(t)`. The image is therefore separable over `E`, hence over `k(t)`, and
  separability descends along the injective `k(t)`-algebra map `k((t)) → k₁((t))`.
- `laurentSeriesMap_map_trace`: the coefficientwise trace of a series over `k₁`, mapped back to
  `k₁`, is the sum of its conjugates under `Gal(k₁/k)` (`trace_eq_sum_automorphisms`).
- `map_trace_mem_endField`: the coefficientwise trace of an element of `endField k₁` lies in
  `endField k`. Each conjugate is separable (`laurentSeriesMap_mem_endField`), so the sum is too,
  and the previous descent applies.

## Coordinates along the trace-dual basis

- `endRingLaurent k : endRing k →+* LaurentSeries k` is the inclusion (`endRingLaurent_apply`,
  `endRingLaurent_injective`). It is compatible with the constants
  (`endRingLaurent_endConstantHom`) and with `endRingMap` (`endRingLaurent_endRingMap`).
- `laurentSeriesMap_C_mul_coeff` and `eq_sum_C_mul_laurentSeriesMap_of_basis`: a Laurent series
  over `k₁` is the sum of its coordinate series along a basis of `k₁` over `k`.
- `traceDualBasis k k₁` is the basis dual to `Module.finBasis k k₁` for the trace form, which is
  nondegenerate because finite fields are perfect. With `b_j` the elements of
  `Module.finBasis k k₁`, its coordinates are `x ↦ Tr(x · b_j)` (`traceDualBasis_coord`). So
  the coordinate series of `z` is the coefficientwise trace of `b_j · z`
  (`map_traceDualBasis_coord`).
- `exists_endRingLaurent_eq_map_coord` and `endRingCoord`: the coordinate series of an element
  of `endRing k₁` lie in `endRing k`. They are separable by `map_trace_mem_endField` and are
  power series because the element is.
- `eq_sum_endRingMap_mul` and `eq_zero_of_sum_endRingMap_mul_eq_zero`: every element of
  `endRing k₁` is `∑ j endRingMap (endRingCoord j y) · d_j` for the trace-dual basis `d_j`, and
  such a sum vanishes only if all coefficients do (coefficientwise linear independence).

## The pushout

- `endRingConstantAlgebra`, `endRingMapAlgebra` and `endRingExtendedConstantAlgebra` are the
  algebra structures, through the constants and through `endRingMap`. They are used as local
  instances, with the scalar towers `endRing_isScalarTower_constants` and
  `endRing_isScalarTower_endRingMap`.
- `endRing_isPushout`: `Algebra.IsPushout k (endRing k) k₁ (endRing k₁)`. The images of the
  trace-dual basis form a basis of `endRing k₁` over `endRing k`, by the previous two lemmas, and
  `IsBaseChange.of_fintype_basis` gives the base change.
- `endRing_isPushout_commRingCat`: the same square as a pushout in `CommRingCat`.
- `endTrait_isPullback`: the square of spectra of `k → endRing k`, `k → k₁`,
  `endRing k → endRing k₁` and `k₁ → endRing k₁` is a pullback of schemes.
