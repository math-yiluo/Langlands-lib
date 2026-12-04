# Vanishing of `F^(∞,∞')` for a nontrivial Kummer character

## Setting

`k` is a finite field, `ℓ` a prime different from the characteristic of `k`,
and the coefficients are the condensed ring of `\bar{\mathbb Q}_\ell`
(`Profinite.padicAlgClRingObj ℓ`). The integer `n ≥ 1` has a primitive `n`-th
root of unity `ζ₀` in `k`, `χ : ℤ/n → \bar{\mathbb Q}_\ell^×` is a character
(`AddChar (ZMod n) (PadicAlgCl ℓ)`), and `ψ` is an additive character of `k`.
The final results assume `χ ≠ 1` and `ψ ≠ 1`, which is the setting of
Laumon (1987), Proposition (2.5.3.1)(ii), printed p. 165. They enter only
through the premise below.

The input is the Kummer sheaf `K_χ(t)` on the punctured source trait `η` at
`∞`, in its uniformizer `t` (`endKummerSheaf k ℓ n hζ₀ .infinity χ`).

## Premise

The main results are conditional on the Library statement
`TameFourierInfinityNearbyVanishingStatement`. Only its second part is used:
for `χ ≠ 1` and `ψ ≠ 1`, the nearby stalk of the tame infinity kernel
`j_!(K_χ(t) ⊗ L_ψ(1/(tt')))` on the chart `𝔸¹_{T'}` vanishes at the point
`(t, s') = (0, s')` (`tameInfinityStrictPoint`). This is the vanishing that
Laumon deduces from Lemme (2.5.3.2), printed p. 167.

## Contents

General statements, for any commutative condensed ring object `Λ`, any field
`k`, and any ring `A` with a map `ι` to the strict henselization of the end
ring:

- `isZero_pointStalkCohomology_of_isZero`: if the derived pullback of a
  complex on the strict special fibre to a point is zero, then all its point
  stalk cohomology modules there are zero. The proof uses that ordinary
  cohomology `H^n(RΓ(Spec ℤ, Ra_* -))` is an additive functor.
- `isZero_pointStalkCohomology_nearby_of_weaklyEtale`: let `u : X₁ ⟶ X₂` be
  weakly étale over the base and `B₁ ≅ Lu^* B₂`. If the nearby stalk of `B₂`
  vanishes at the image `w'` of a point `w` of the strict special fibre of
  `X₁`, then the nearby stalk cohomology of `B₁` at `w`, computed on the
  second vertex of the chosen specialization triangle, vanishes in every
  degree. It uses `isZero_chartNearbyStalk_pullback_of_weaklyEtale` from
  `WeaklyEtaleChartNearbyStalk`.

The Kummer case:

- `isZero_localFourierNearbyStalk_kummer_of_tameInfinityKernel`: if the nearby
  stalk of the tame infinity kernel vanishes at `(0, s')`, then the degree-one
  nearby stalk `localFourierNearbyStalk` of the local `(∞,∞')` kernel of
  `K_χ(t)` vanishes at the closed pair. The map
  `u = localFourierToTameInfinityChart` is weakly étale, sends the closed pair
  to `(0, s')` (`localFourierStrictPoint_comp_toTameInfinityChart`), and pulls
  the tame infinity kernel back to the local kernel
  (`nonempty_iso_localFourierToTameInfinityChart_tameInfinityKernel` in
  `LocalFourierTameInfinityKernel`).
- `isZero_localFourierNearbyStalk_kummer_infinityInfinity` applies this to
  the premise.
- `isZero_localFourierInfinityInfinity_kummer`: given the premise, `χ ≠ 1`
  and `ψ ≠ 1`, the local Fourier transform
  `localFourierInfinityInfinity ℓ ψ (endKummerSheaf k ℓ n hζ₀ .infinity χ)`
  is zero. This is the last formula of Laumon (2.5.3.1)(ii),
  `F^(∞,∞')(V_χ) = 0`, and the last conjunct of the Kummer part of
  `LocalFourierTameCharacterStatement`. The degree-one nearby stalk is
  identified with the local transform by `localFourierNearbyComparisonIso`
  from `LocalFourierNearby`.
- `localFourierInfinityInfinityKummerIsoZero` is the corresponding
  isomorphism with the zero module.

## Source

Laumon (1987), Proposition (2.5.3.1)(ii), printed p. 165, and its proof with
Lemme (2.5.3.2), printed pp. 166–167. Laumon shows that the vanishing cycles
at `(∞,∞')` vanish. The Lean proof goes through the nearby stalk instead: at
the closed pair the special stalk of the local kernel is zero, so the nearby
and vanishing stalks agree there.
