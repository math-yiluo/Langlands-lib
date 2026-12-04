# Local Fourier integrals in the scalar basis

At a finite place `p` of the number field `F`, the local zeta integral of
the algebra `B_p = F_p ⊗_F A` uses the Fourier transform with kernel
`ψ(Trd(y x))`, as in Godement and Jacquet, *Zeta Functions of Simple
Algebras*, LNM 260 (1972), formula (3.1), printed p. 29. The adelic
Fourier analysis of the Library is written in scalar row coordinates with
the ordinary coordinate pairing. This module compares the two.

## Definitions

- `finiteZetaRowChart F A p` is the homeomorphism from `B_p`, with its
  module topology over `F_p`, to `F_p^d` with the canonical topology,
  given by coordinates in the base change of the global basis
  `Module.finBasis F A`. Here `d = dim_F A`.
- `finiteZetaCharacter F p` is the restriction of the standard global
  additive character of `F` to `F_p`, as a nontrivial unitary character.
- `finiteZetaRowTest F A p φ` is the test `φ` read in these coordinates,
  `φ ∘ (finiteZetaRowChart F A p)⁻¹`. `finiteZetaRowTest_apply_chart`
  records that it recovers the value of `φ`.
- `finiteZetaAddHaar F A p` is the pullback to `B_p` of the product
  measure on `F_p^d` of the self-dual measure of `F_p` for the standard
  character. `finiteZetaAddHaar_isAddHaar` proves that it is an additive
  Haar measure for the module topology and the Borel σ-algebra
  `placeBorel p`.
- `localTraceFrequency F A p y` is the row
  `j ↦ Trd(y · (1 ⊗ b_j))` of reduced traces against the basis vectors.

## Fourier comparison

`simpleFourier_eq_padicRowFourier` states that, for the character
`finiteZetaCharacter F p` and the measure `finiteZetaAddHaar F A p`, the
simple-algebra Fourier transform of `φ` at `y`, taken with the reduced
trace of degree `reducedDegree F A`, equals the row Fourier transform of
`finiteZetaRowTest F A p φ` at the frequency `localTraceFrequency F A p y`.
Here the row transform uses the standard local character and the
self-dual measure. Expanding `x` in the basis writes `Trd(y x)` as the
sum of the products of the coordinates of `x` with the trace frequencies.
The measure is the image of the row measure under the inverse chart, so
the two integrals agree by change of variables.
