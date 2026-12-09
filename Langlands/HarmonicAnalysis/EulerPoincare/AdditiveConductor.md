# The conductor exponent of an additive character

Let `F` be a nonarchimedean local field with ring of integers `𝒪_F` and maximal ideal `𝔭`, and
`ψ` a nontrivial unitary additive character of `F`. The set of `x ∈ F` with `ψ(x 𝒪_F) = 1` is a
fractional ideal `𝔭^c`; the integer `c = c(ψ)` is the conductor exponent of `ψ`, a standard
notion of local harmonic analysis. This module proves its existence, with orders measured by `ordK F` of `Langlands.Algebra.DivisionColumnDegree`
(`ordK F x = -log v(x)`, so `ordK F x ≥ 0` means `x` is integral), and records two elementary
facts on orders in `F` used for it. The conductor exponent enters the computation of volumes of
lattices in the Lie algebra of an inner form of `GL_n` for the self-dual Haar measure attached to
`ψ ∘ Trd`.

## Statements

All declarations are in the namespace `Langlands.HarmonicAnalysis.EulerPoincare`.

### Orders in `F`

- `valuation_le_valuation_iff_ordK`: for nonzero `a, b`, `v(a) ≤ v(b)` if and only if
  `ord(b) ≤ ord(a)`.
- `mem_integer_iff_ordK`: a nonzero `a` lies in `𝒪_F` if and only if `0 ≤ ord(a)`.
- `ordK_inv`: `ord(a⁻¹) = -ord(a)` for `a ≠ 0`.
- `exists_ordK_eq`: every integer is the order of a nonzero element of `F`.

### The conductor exponent

- `exists_additiveConductor`: for every unitary additive character `ψ` there is an integer `c`
  such that, for all `x ∈ F`, `ψ(x y) = 1` for every `y ∈ 𝒪_F` if and only if `x = 0` or
  `c ≤ ord(x)`.
- `additiveConductorExp ψ`: such an integer `c(ψ)` (it is unique, by `exists_ordK_eq`), with its
  defining property `additiveConductorExp_spec`.
- `additiveConductorExp_eq_zero`: if `ψ` has conductor `𝒪_F`, that is `ψ(x 𝒪_F) = 1` exactly
  when `x ∈ 𝒪_F`, then `c(ψ) = 0`.

## Proofs

`valuation_le_valuation_iff_ordK` unfolds `ordK` as minus the logarithm of the image of the
valuation in `ℤᵐ⁰` under the order isomorphism `valueGroupWithZeroIsoInt`, which preserves and
reflects `≤`. `mem_integer_iff_ordK` compares with `v(1)`, and `ordK_inv` is `ordK_mul` applied to
`a⁻¹ a = 1`. For `exists_ordK_eq`, the valuation is surjective onto the value group, so some `x`
has valuation the preimage of `exp(-k)`; it is nonzero since that value is nonzero.

For `exists_additiveConductor`, let `A = {x : ψ(x y) = 1 for all y ∈ 𝒪_F}`. It contains `0` and
is stable under multiplication by `𝒪_F`. Since `𝒪_F` is a compact additive subgroup, its
annihilator for the pairing `(x, y) ↦ ψ(x y)` is a neighbourhood of `0`
(`annihilator_mem_nhds_zero`), so it contains a ball `{x : v(x) ≤ v(s)}` with `s ≠ 0`
(`exists_setOf_valuation_le_subset`); in particular `A` has a nonzero element. Since `ψ` is
nontrivial there is `z` with `ψ(z) ≠ 1`, so `z ≠ 0`. Every nonzero `x ∈ A` has
`ord(x) > ord(z)`: otherwise `x⁻¹ z ∈ 𝒪_F` and `ψ(z) = ψ(x · x⁻¹ z) = 1`. Hence the orders of
nonzero elements of `A` are bounded below and attain a least value `c`
(`Int.exists_least_of_bdd`), at some `x₀ ∈ A`. If `x ∈ A` is nonzero then `c ≤ ord(x)` by
minimality. Conversely, if `x ≠ 0` and `c ≤ ord(x)` then `x₀⁻¹ x ∈ 𝒪_F`, so
`x = x₀ · (x₀⁻¹ x) ∈ A` by stability of `A` under `𝒪_F`.

`additiveConductorExp_eq_zero`: `1 ∈ 𝒪_F` gives `c(ψ) ≤ ord(1) = 0`; an element `x` of order
`c(ψ)` (from `exists_ordK_eq`) lies in `A = 𝒪_F`, so `0 ≤ c(ψ)`.
