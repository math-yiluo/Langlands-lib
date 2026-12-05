# Restricting the Fourier transform of a Kummer line to a punctured end

## Setting

`k` is a finite field, `ℓ` a prime different from the characteristic of `k`,
and the coefficients are the condensed ring of `\bar{\mathbb Q}_\ell`
(`Profinite.padicAlgClRingObj ℓ`). The integer `n ≥ 1` has a primitive `n`-th
root of unity `ζ₀` in `k`, so a character `χ : ℤ/n → \bar{\mathbb Q}_\ell^×`
(written additively as `AddChar (ZMod n) (PadicAlgCl ℓ)`) gives the arithmetic
Kummer line `K_χ` on `𝔾_m` over `k`. `ψ` is an additive character of `k`.
This is the setting of Laumon (1987), (1.4.3), printed p. 149, for a nontrivial
`χ`.

## Statement

For `χ ≠ 1` and an end `e` of the line (`0` or `∞`) with punctured trait `η_e`
and uniformizer `t`, `arithmeticKummerFourierEndIso` is an isomorphism, in the
derived category of `η_e`, between

- the derived pullback along `η_e → 𝔸¹` of the arithmetic Fourier transform of
  `j_! K_χ [1]`, and
- `(K_{χ'}(t) ⊗ G(χ, ψ)) [1]`, the shifted complex `endKummerGaussComplex` with
  `χ' = χ⁻¹` when `e = 0` and `χ' = χ` when `e = ∞`.

Here `j : 𝔾_m → 𝔸¹` is the inclusion and `G(χ, ψ)` is the Gauss line `gaussLine`
on `Spec k`, pulled back along the structure map of `η_e`. The only hypothesis on
the characters is `χ ≠ 1`, which the global formula requires; `ψ` is arbitrary
in the Lean statement.

## Source and role

The isomorphism restricts Laumon's arithmetic formula
`F_ψ(j_! K_χ [1]) ≅ j_! K_{χ⁻¹} [1] ⊗ G(χ, ψ)`, Proposition (1.4.3.2)(iii),
printed p. 150, available as `arithmeticKummerFourierIso`, to the punctured
trait of an end. It is the global input for the Kummer computations in the
proof of Proposition (2.5.3.1), printed pp. 165–167.

## Proof

The map from the punctured trait to the line factors through `𝔾_m`. The unit of
the open extension and restriction adjunction cancels extension by zero on this
open. The restricted target Kummer line is expressed in the uniformizer by
`endCoordinateKummerPullbackIso`: the coordinate of the line is `t` at zero and
`1/t` at infinity, so `K_{χ⁻¹}` becomes `K_{χ⁻¹}(t)` at zero and `K_χ(t)` at
infinity. The Gauss line is pulled back from `Spec k`, and its pullback uses the
arithmetic structure map of the punctured trait. The strong monoidal derived
pullback and the shift comparison for the tensor product retain the shift `[1]`
of the global formula.

`puncturedEndExtensionIso` identifies the pullback of extension by zero to the punctured trait with pullback through the multiplicative group, using the open-immersion unit.
