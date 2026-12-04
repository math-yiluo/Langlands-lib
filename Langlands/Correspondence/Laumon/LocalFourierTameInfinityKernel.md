# The local `(∞,∞')` kernel as a pullback of the tame infinity kernel

## Setting

`k` is a finite field, `ℓ` a prime different from the characteristic of `k`,
and the coefficients are the condensed ring of `\bar{\mathbb Q}_\ell`
(`Profinite.padicAlgClRingObj ℓ`). The integer `n ≥ 1` has a primitive `n`-th
root of unity `ζ₀` in `k`. `χ : ℤ/n → \bar{\mathbb Q}_\ell^×` is a character
(written additively as `AddChar (ZMod n) (PadicAlgCl ℓ)`) with Kummer line
`K_χ` on `𝔾_m`, and `ψ` is an additive character of `k`. The identification in
this module holds for all `χ` and `ψ`, trivial or not.

`T` is the source trait at `∞`, with uniformizer `t` and punctured trait `η`;
`T'` is the target trait at `∞'`, with uniformizer `t'` and punctured trait
`η'`. The local Fourier product is `T ×_k T'` (`localFourierProduct`), and
`η × η'` is its open `localFourierBothPunctured`, the open of definition of
the phase `(∞,∞')`.

The tame infinity chart `𝔸¹_{T'}` (`tameInfinityChart`) has coordinate `t`.
Its kernel `tameInfinityKernel` is `j_!(K_χ(t) ⊗ L_ψ(1/(tt')))`, the extension
by zero from the open `tt' ≠ 0` (`tameInfinityKernelOpen`).
The map `u : T ×_k T' ⟶ 𝔸¹_{T'}` over `T'` (`localFourierToTameInfinityChart`)
has coordinate the source uniformizer `t`. Its definition and weak étaleness
are in `LocalFourierTameInfinityChart`.

## Statement

`nonempty_iso_localFourierToTameInfinityChart_tameInfinityKernel`: the
derived pullback `Lu^*` of the tame infinity kernel is isomorphic to the local
Fourier kernel of the phase `(∞,∞')` (`localFourierKernel ℓ ψ .infinityInfinity`)
applied to the Kummer input `K_χ(t)` on `η`
(`localFourierInput ℓ (endKummerSheaf k ℓ n hζ₀ .infinity χ)`). The statement
is `Nonempty` of an isomorphism.

## Contents

Geometry:

- `localFourierBothPuncturedSource` and `localFourierBothPuncturedTarget` are
  the projections of `η × η'` to `η` and `η'`;
  `localFourierBothPunctured_inclusion_source` and
  `localFourierBothPunctured_inclusion_chart` compare them with the
  projections of `T ×_k T'`.
- `range_puncturedEndToTrait`: the image of a punctured end trait is the basic
  open of its uniformizer. `range_localFourierBothPunctured_inclusion` and
  `preimage_tameInfinityKernelOpen` show that `η × η'` and the preimage under
  `u` of the open `tt' ≠ 0` are the same set: the points where `t` and `t'`
  are both invertible.
- `localFourierBothPuncturedIso` identifies the two opens.
  `localFourierBothPuncturedToKernelOpen` is the restriction
  `u_W : η × η' ⟶ {tt' ≠ 0}` of `u`.
  `isPullback_localFourierBothPuncturedToKernelOpen` proves that the square
  formed by `u_W`, `u` and the two open inclusions is cartesian.
  `quasiCompact_localFourierBothPuncturedInclusion` records that the inclusion
  of `η × η'` is quasi-compact.
- `localFourierBothPuncturedPlaneMap` is the map `planeMap` of the phase
  `(∞,∞')`, with coordinates `(1/t, 1/t')`, typed into the affine plane written
  as a fibre product. `localFourierBothPuncturedToKernelOpen_over` and
  `localFourierBothPuncturedPlaneMap_over` place `u_W` and this map over
  `Spec k`.

Sections:

- `puncturedEndToTrait_appTop_ΓSpecIso_inv`,
  `localFourierToTameInfinityChart_appTop_coord`,
  `inclusion_appTop_sourceUniformizer` and
  `inclusion_appTop_targetUniformizer` compute the restrictions of the
  coordinate and of both uniformizers to `η × η'`.
- `localFourierBothPuncturedToKernelOpen_appTop_eq`: the inverse of `tt'` on
  the open `tt' ≠ 0` pulls back under `u_W` to the pullback of the pairing
  `xx'` of the plane along `localFourierBothPuncturedPlaneMap`. This is the
  identity `1/(tt') = (1/t)·(1/t')`.

Kernel:

- `nonempty_iso_localFourierBothPunctured_artinSchreier`: the
  Artin–Schreier factor `L_ψ(1/(tt'))` pulls back under `u_W` to the pullback
  of the Fourier kernel `L_ψ(xx')` along the plane map. Both are
  Artin–Schreier sheaves of the same section. The proof applies
  `nonempty_iso_condensedArtinSchreierSheafOf_derivedPullback` to both maps.
- `nonempty_iso_localFourierToTameInfinityChart_tameInfinityKernel`, the
  statement above.

## Proof of the kernel identification

The open base change `derivedOpenExtensionPullbackIso` for the cartesian
square moves `Lu^*` past the extension by zero, which gives the extension by
zero from `η × η'` of `Lu_W^*(K_χ(t) ⊗ L_ψ(1/(tt')))`. Derived pullback is
strong monoidal, so this is the tensor product of the two pulled-back factors.
For the Kummer factor, the map from `η × η'` to `𝔾_m` given by the coordinate
`t` factors through the projection to `η` and the map `η → 𝔾_m` sending the
coordinate to the uniformizer; this is proved with `gm_hom_ext`.
`endUniformizerKummerPullbackIso` identifies the pullback of `K_χ` along the
latter map with `K_χ(t)` on `η`. `leftDerivedUpperStarLowerShriekIsoOfEq`
rewrites this as the restriction to `η × η'` of the extension by zero of the
input from `η` to `T`. The Artin–Schreier factor is the previous lemma. The
local Fourier kernel of the phase `(∞,∞')` is by definition the extension by
zero from `η × η'` of exactly this tensor product.

## Source and role

In the proof of Proposition (2.5.3.1)(ii) of Laumon (1987), printed
pp. 166–167, the vanishing of `F^(∞,∞')(V_χ)` is reduced to the vanishing at
`(∞,∞')` of the vanishing cycles, relative to the projection to the target
trait, of the extension by zero of `K_χ(y) ⊗ L_ψ(1/(yy'))`, where `y` and `y'`
are the uniformizers at `∞` and `∞'`. Laumon computes them on a product of a
line in the coordinate `y` with the target trait, factors the projection
through the affine chart `h(y, y') = (yy', y')` of a blow-up, and applies
Lemme (2.5.3.2). The Library states the needed nearby-cycle vanishing on the
chart `𝔸¹_{T'}` with the kernel `tameInfinityKernel`
(`TameFourierInfinityNearbyVanishingStatement`). This module supplies the
comparison that Laumon leaves implicit: the trait product `T ×_k T'` of the
local transform maps to that chart by `u`, and the local kernel is the
pullback of the chart kernel.
