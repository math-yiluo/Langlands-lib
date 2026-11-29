# Orders of units of `A[1/π]` at primes containing `π`

Helper module of the proof of `Langlands.AbelianScheme.OmegaMinimalOpenStatement`. It contains
no `sorry` and no new axioms.

## Mathematical content

Let `A` be a commutative ring, `π ∈ A` a non-zero-divisor and `L = A[1/π]` (any `L` with
`IsLocalization.Away π L`). For a prime `P` of `A` such that `A_P` is a domain in which `π` is a
prime element, every unit `c` of `L` has an *order at `P`*: an integer `n` with
`t · c = s · π^n` in `L` for some `s, t ∉ P`. When `π` is not a unit of `A` (for instance when
`A` is local and `π` lies in its maximal ideal), the integer `n` in a representation
`π^n · u` with `u` a unit of `A` is unique.

This is the commutative algebra behind the order of a rational section of an invertible sheaf
along the special fibre of a smooth scheme over a discrete valuation ring (Bosch, Lütkebohmert
and Raynaud, *Néron Models*, 1990, §4.3, the definition of `ord_ζ f` preceding Lemma 1, printed
p. 104): there the unit `c` is the quotient of the rational section by a local generator, and
`A` is a ring of sections in which `π` cuts out the special fibre with multiplicity one. The
source works at the generic point `ζ` of the special fibre, where the local ring is a discrete
valuation ring; this module works at an arbitrary prime `P` containing `π`.

## Declarations

Namespace `Langlands.CommutativeAlgebra.UniformizerUnitOrder`.

- `awayUnit L π`: the image of `π` in `L`, as a unit of `L`; `coe_awayUnit` computes its value.
- `powers_le_nonZeroDivisors`: the powers of a non-zero-divisor are non-zero-divisors.
- `exists_zpow_mul`: the existence of the order. Hypotheses: `π` a non-zero-divisor of `A`,
  `IsLocalization.Away π L`, `Ap` a localization of `A` at the prime `P` that is a domain, and
  the image of `π` in `Ap` prime. Conclusion: for every unit `c` of `L` there are `n : ℤ` and
  `s, t ∉ P` with `t · c = s · (awayUnit L π)^n` in `L`.
- `zpow_injective`: the uniqueness of the order. If `π` is a non-zero-divisor and not a unit of
  `A`, and `π^n · u = π^m · v` in `L` for units `u, v` of `A`, then `n = m`.
- `isDomain_and_prime_of_smooth`: let `R` be a discrete valuation ring with uniformizer `π`,
  `A` a smooth `R`-algebra and `P` a prime of `A` containing the image of `π`. Then every
  localization `Ap` of `A` at `P` is a domain, and the image of `π` in `Ap` is prime.

## Proofs

`exists_zpow_mul`. Write `c = a / π^k` and `c⁻¹ = a' / π^l` with `a, a' ∈ A`. Then
`a · a' = π^(k+l)` in `L`, hence in `A`, because the localization map is injective on
non-zero-divisors (cancel the power of `π` given by `IsLocalization.eq_iff_exists`). In `Ap`,
`a` divides a power of the prime `π`, so `a` is associated to some `π^i` (`dvd_prime_pow`):
`a · u = π^i` with `u` a unit of `Ap` (with `a` and `π` mapped into `Ap`), that is,
`a = π^i · u⁻¹`. Writing `u⁻¹ = s / t` with `s, t ∉ P` (`s ∉ P` because `u⁻¹` is a unit of
`Ap`, `IsLocalization.AtPrime.isUnit_mk'_iff`) gives `a · t = π^i · s` in `Ap`, hence
`h · a · t = h · π^i · s` in `A` for some `h ∉ P`. Mapping to `L` and dividing by `π^k` gives
the claim with `n = i − k` and the pair `h · s`, `h · t`.

`zpow_injective`. By symmetry let `m ≤ n` and `n = m + k`. Cancelling the unit `π^m` of `L`
leaves `π^k · u = v` in `L`, hence in `A` since `A → L` is injective. If `k > 0`, then `π`
divides the unit `v`, so `π` is a unit, a contradiction.

`isDomain_and_prime_of_smooth`. That `Ap` is a domain is the theorem
`Algebra.Smooth.isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime`
(local rings of a smooth algebra over a normal domain are normal domains), applied over `R`.
For primality the statement is transported to the standard localization
`Localization.AtPrime P` along `IsLocalization.algEquiv`. The prime `p = P ∩ R` is nonzero, as
it contains `π`, hence is the maximal ideal `(π)` of `R`. The quotient
`A_P / p A_P = A_P / π A_P` is the localization of the fibre ring `κ ⊗_R A` at the prime `q`
corresponding to `P` (`FibreLocalDomain.exists_fiber_prime` and Mathlib's
`Ideal.Fiber.algEquivAux₂`); the fibre ring is smooth over the residue field `κ`, so the same
theorem shows this localization is a domain. Hence `π A_P` is a prime ideal. Finally `π` is
nonzero in `A_P`: `A_P` is flat over `R` (smooth implies flat, localization is flat), so
multiplication by the nonzero element `π` of the domain `R` is injective on `A_P`. A nonzero
element generating a prime ideal is prime (`Ideal.span_singleton_prime`).
