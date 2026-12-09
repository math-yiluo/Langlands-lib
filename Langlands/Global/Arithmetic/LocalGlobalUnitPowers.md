# Local and global powers of elements and units of number fields

This module, in the namespace
`Langlands.Global.Arithmetic.LocalGlobalUnitPowers`, derives two
local–global statements about powers in a number field `K` from the
Library's proof of Artin and Tate, *Class Field Theory*, AMS Chelsea
edition (2009), Chapter IX, Section 1, Theorem 1, printed pp.65–66
(PDF pp.74–75), registered source `artin-tate-2009-class-field-theory`.
Places are the actual finite places `HeightOneSpectrum (𝓞 K)` with their
adic completions.

## Definitions

- `integerUnitsMap : (𝓞 K)ˣ →* Kˣ` is the inclusion of the units of the
  ring of integers, `Units.map` of the algebra map `𝓞 K → K`.
- `IsLocalPower k w a`, for `k : ℕ`, a finite place `w` and `a : Kˣ`,
  says that the image of `a` in the units of the completion `K_w` is a
  `k`-th power of a unit of `K_w`. `IsLocalPower.mul` shows that the
  condition is closed under products and `IsLocalPower.pow_mul` that
  every `a ^ k` satisfies it.

## Kummer descent

`exists_pow_eq_of_eventually_pow`: if `n ≠ 0`, `K` contains a primitive
`n`-th root of unity, and `a : Kˣ` is an `n`-th power in `K_v` for all
but finitely many finite places `v`, then `a = b ^ n` for some
`b : Kˣ`. This is the roots-of-unity case of the source theorem. The
proof reduces to prime powers `p ^ r` dividing `n` by
`PowerDescent.exists_unit_pow_eq_of_prime_power_dvd`; for each, a power
`ζ ^ k` of the given primitive root (with `n = p ^ r * k`) is a primitive
`p ^ r`-th root of unity, a local `n`-th root `c` gives the local
`p ^ r`-th root `c ^ k`, and
`LocalPowerDescent.exists_pow_eq_of_eventually_primePow` gives the
global `p ^ r`-th root.

## Roots of units

`exists_unit_eq_of_pow_eq`: if `m ≠ 0`, `u` is a unit of `𝓞 K` and
`b : K` satisfies `b ^ m = u`, then `b` is (the image of) a unit of
`𝓞 K`. Indeed `b` is integral over `ℤ` because its power `u` is, so `b`
lies in `𝓞 K`, and a power of `b` being a unit makes `b` a unit.
`exists_unit_pow_eq_of_integerUnitsMap` restates this for units: a unit
of `𝓞 K` that is an `m`-th power in `Kˣ` is the `m`-th power of a unit
of `𝓞 K`. Neither result uses that `K` is a number field.

## Finitely many places detect powers of units

`exists_finset_unit_pow_of_isLocalPower`: for `m ≠ 0` and a finite set
`S` of finite places there is a finite set `T` of finite places,
disjoint from `S`, such that every unit `u` of `𝓞 K` with
`IsLocalPower (2 * m) w (integerUnitsMap u)` for all `w ∈ T` is the
`m`-th power of a unit of `𝓞 K`.

Proof. The unit group `G = (𝓞 K)ˣ` is finitely generated (Dirichlet's
unit theorem, as the Mathlib instance), so its subgroup `H` of
`2m`-th powers has finite index
(`Subgroup.finiteIndex_range_powMonoidHom_of_fg`). Call a coset `q` of
`H` bad when its chosen representative `q.out` is not an `m`-th power in
`G`. For a bad coset, the Library's theorem
`Langlands.Global.almostEverywherePowerHalfStatement`, the proof of
`AlmostEverywherePowerHalfStatement` (local `2m`-th powers at all
finite places outside `S` give a global `m`-th power in `Kˣ`), together
with `exists_unit_pow_eq_of_integerUnitsMap` shows that there is a place
`w ∉ S` at which `q.out` is not a local `2m`-th power; choose one such
place for each bad coset and let `T` be the finite set of chosen places.
Now let `u` be a local `2m`-th power at every place of `T`, and write
`q.out = u * z ^ (2m)` for its coset `q`. If `q` were bad, `q.out` would
be a local `2m`-th power at the place chosen for `q`, by
`IsLocalPower.mul` and `IsLocalPower.pow_mul`, contrary to the choice.
So `q.out = y ^ m` and `u = (y * (z ^ 2)⁻¹) ^ m`.

The doubled exponent `2m` comes from the form of the source theorem
used, `AlmostEverywherePowerHalfStatement`, which concludes an `m`-th
power from local `2m`-th powers.
