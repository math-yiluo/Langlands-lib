# Finite-block formulas for both adelic zeta tests

The global functional equation in Godement and Jacquet, *Zeta Functions
of Simple Algebras*, LNM 260 (1972), Theorem 13.8 and the proof of
Corollary 13.8, printed pp. 179–181, uses factorizable Schwartz–Bruhat
functions on the adelic algebra and their Fourier transforms for the
pairing `ψ(Trd(y x))`. This module constructs such tests with prescribed
local factors on a finite block of places `S`. It shows that both the
test and its Fourier transform factor on the unit group as a product over
`S` times a function on the complementary subgroup.

## Statement

Let `C = finiteFactorComplement F G (finitePlaceSelection F S)` be the
subgroup of adelic points of `G = FiniteAlgebraUnits.groupScheme
(Module.finBasis F A)` with trivial components at the places of `S`. For
`z = (z_p)_{p ∈ S}` with `z_p ∈ G(F_p)` and `k ∈ C`, let `x` be the unit
of the adelic algebra corresponding to `insertFiniteFactors z · k`.

`DivisionZetaTestProductStatement F A S` assumes that `S` contains
`standardGlobalAdditiveSupport F`, the finite set fixed in the Library
outside which the standard global additive character is unramified. Fix
Schwartz functions `ΦR` and `ΦC` on the real and complex coordinate rows
at the archimedean places. The statement gives functions `Φext` and
`ΦdualExt` on `C`, depending only on these archimedean tests, with the
following property. For every family of local Schwartz–Bruhat functions
`φ p` on `F_p ⊗_F A` for `p ∈ S`, there is a function `Φ` on the adelic
algebra such that:

- `Φ` is Schwartz–Bruhat (`IsSchwartzBruhat`). It is the restricted
  tensor in scalar row coordinates of `ΦR`, `ΦC`, the row tests
  `finiteZetaRowTest F A p (φ p)` at `p ∈ S`, and the indicator of the
  integral row at the other finite places;
- `Φ(x) = (∏_{p ∈ S} φ_p(z_p)) · Φext(k)`;
- `fourier F A Φ (x) = (∏_{p ∈ S} φ̂_p(z_p)) · ΦdualExt(k)`. Here
  `fourier` is the global transform for the standard adelic character
  and the additive measure of covolume one. The local transform
  `φ̂_p = simpleFourier (finiteZetaCharacter F p) (reducedDegree F A)
  (finiteZetaAddHaar F A p) (φ p)` uses the restriction of the standard
  character and the pulled-back self-dual measure of
  `DivisionZetaLocalFourier`.

In both products the local point `z_p` is read in `F_p ⊗_F A` through
`placeUnitChart`.

## Proof

`divisionZetaTestProduct` proves the statement. The test `Φ` is the
restricted tensor composed with `rowCoordinates F A`. Its value at `x`
splits as the product of the row tests at `p ∈ S`, evaluated at the
coordinates of `z_p`, and the exterior factor `rowExteriorFactor`. The
exterior factor depends only on the coordinates of `x` at the places
outside `S`, and these coincide with the coordinates of `k`.

For the Fourier transform, `divisionZetaTraceCoordinate` expresses the
reduced-trace pairing in scalar coordinates and turns `fourier F A Φ` into the adelic row Fourier transform
at the trace frequency row. Because `S` contains the support of the
standard character, `restrictedTensorFourier` factors the row transform
of the restricted tensor into local row transforms. At `p ∈ S`,
`simpleFourier_eq_padicRowFourier` identifies the local row transform at
the local trace frequency with `φ̂_p(z_p)`. At the remaining places the
scalar coordinates and the trace frequencies of `x` again depend only on
`k`. Consequently the complementary functions are the same for all
finite tests `φ` and the same archimedean tests.
