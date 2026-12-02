# Indices of the principal unit filtration of a local field

Module `Langlands.LocalField.UnitFiltrationIndex`, namespace `Langlands.FML`, at an arbitrary
universe `u`.

## Objects

`F` is a nonarchimedean local field (`IsNonarchimedeanLocalField F`) with valuation ring `𝒪[F]`,
maximal ideal `𝔪`, residue field `𝓀[F]` of order `q = Nat.card 𝓀[F]`, normalized valuation
`ord F` and uniformizer `ϖ = LocalField.uniformizer F`. `U^n = FML.unitFiltration F n` is the
unit filtration of `Langlands.LocalFactor.FML.Valuation`: `U^0 = 𝒪[F]ˣ` and, for `n ≥ 1`,
`U^n = 1 + 𝔪^n`, as subgroups of `Fˣ`.

## Results

- `mem_unitFiltration_iff_of_pos`: for `n ≥ 1`, a unit `u ∈ Fˣ` lies in `U^n` if and only if
  `n ≤ ord F (u - 1)`. The condition that `u` be an integral unit is then automatic.
- `unitFiltration_succ_le` and `unitFiltration_le_of_le`: `U^(n+1) ≤ U^n` for `n ≥ 1`, and
  `U^b ≤ U^a` for `1 ≤ a ≤ b`.
- `relIndex_unitFiltration_succ`: `[U^n : U^(n+1)] = q` for `n ≥ 1`, stated as
  `(unitFiltration F (n + 1)).relIndex (unitFiltration F n) = Nat.card 𝓀[F]`.
- `relIndex_unitFiltration`: `[U^a : U^b] = q^(b-a)` for `1 ≤ a ≤ b`.

The index `[U^n : U^(n+1)] = q` is the classical isomorphism `U^(n)/U^(n+1) ≅ 𝔬/𝔭` for
`n ≥ 1` of Neukirch, *Algebraic Number Theory* (1999, registered as
`neukirch-1999-algebraic-number-theory`), Chapter II, Proposition (3.10), printed p. 122
(PDF p. 137), which uses the same map `1 + ϖ^n a ↦ a mod 𝔭`.

## Proof

`mem_unitFiltration_iff_of_pos` unfolds `U^(m+1)` into its two conditions, `ord F u = 0` and
`m + 1 ≤ ord F (u - 1)`; the first follows from the second, because `ord F (u - 1) > 0 = ord F 1`
gives `ord F u = ord F 1` by the strict ultrametric inequality. The monotonicity lemmas compare
the congruence conditions.

For `n ≥ 1`, the private homomorphism `levelMap` sends `u ∈ U^n` to the residue class of
`(u - 1)/ϖ^n`, which is integral because `ord F (u - 1) ≥ n`, in the additive group of `𝓀[F]`
(written multiplicatively). It is a homomorphism because
`(uv - 1)/ϖ^n - (u - 1)/ϖ^n - (v - 1)/ϖ^n = (u - 1)(v - 1)/ϖ^n` has valuation at least
`2n - n ≥ 1`. It is surjective: for `a ∈ 𝒪[F]`, the element `1 + aϖ^n` is a nonzero element of
`U^n` (it is not `0` because `ord F (aϖ^n) ≥ n > 0 = ord F (-1)`) and maps to the class of `a`. Its
kernel is `U^(n+1) ∩ U^n`, since `(u - 1)/ϖ^n ∈ 𝔪` exactly when `n + 1 ≤ ord F (u - 1)`. The first
isomorphism theorem (`QuotientGroup.quotientKerEquivOfSurjective`) then gives
`[U^n : U^(n+1)] = |𝓀[F]| = q`.

`relIndex_unitFiltration` follows by induction on `b - a`, using the multiplicativity of
relative indices along the chain `U^(a+k+1) ≤ U^(a+k) ≤ U^a`
(`Subgroup.relIndex_mul_relIndex`).
