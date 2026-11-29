# Connected spectra of polynomial and Laurent series rings

For a commutative ring `R` with connected spectrum, the module proves that `Spec R[X]` and
`Spec R((X))` are connected, where `R((X))` is Mathlib's `LaurentSeries R`. Katz (1986),
Proposition (1.4.2), p. 79, uses these two facts for `R[T]` and `R((T⁻¹))`. The variable of the
Laurent series ring plays no role, so the result applies to `R((T⁻¹))`.

## Main results

- `Langlands.RingTheory.connectedSpace_primeSpectrum_iff`: `PrimeSpectrum R` is connected if
  and only if `R` is nontrivial and every idempotent of `R` is `0` or `1`. Mathlib's
  `PrimeSpectrum.isClopen_iff` identifies the clopen subsets of the spectrum with the basic opens
  of idempotents. `PrimeSpectrum.basicOpen_injOn_isIdempotentElem` shows that distinct
  idempotents have distinct basic opens.
- `Langlands.RingTheory.LaurentSeries.connectedSpace_primeSpectrum`: if `Spec R` is connected, so
  is `Spec R((X))`.
- `Langlands.RingTheory.Polynomial.connectedSpace_primeSpectrum`: if `Spec R` is connected, so
  is `Spec R[X]`.

## Idempotent Laurent series

Let `R` have connected spectrum and let `e` be an idempotent of `R((X))`. The proof of
`LaurentSeries.isIdempotentElem_eq_zero_or_one` shows that `e` is `0` or `1` in four steps.

1. At each prime `P` of `R`, the coefficientwise image of `e` in `(R/P)((X))` is idempotent
   (`HahnSeries.isIdempotentElem_map`). Laurent series over the domain `R/P` form a domain, so
   this image is `0` or `1`. Hence either every coefficient of `e` lies in `P`, or `1 - e₀` and
   every coefficient `eₙ` with `n ≠ 0` lie in `P`.
2. The zero locus of the constant coefficient `e₀` therefore has the zero locus of `1 - e₀` as
   its complement, so it is clopen. By connectedness it is empty or everything.
3. In the first case every coefficient of `1 - e` lies in every prime and is nilpotent. In the
   second case the same holds for the coefficients of `e`.
4. `LaurentSeries.eq_zero_of_isIdempotentElem_of_isNilpotent_coeff` shows that an idempotent
   Laurent series with nilpotent coefficients is zero. The coefficients in the finitely many
   degrees from the order of `e` up to `0` generate a finitely generated ideal `J` of nilpotent
   elements, so `J ^ k = 0` for some `k`. Modulo `J`, the image of `e` is an idempotent Hahn
   series with no coefficient in degrees `≤ 0`, so it is zero
   (`HahnSeries.eq_zero_of_isIdempotentElem_of_coeff_eq_zero`): otherwise its order `n` would be
   positive, while `n + n ≤ n` since the order of a product is at least the sum of the orders.
   Thus every coefficient of `e` lies in `J`. Then every coefficient of
   `e = e ^ (k + 1)` lies in `J ^ (k + 1) = 0` (`HahnSeries.coeff_pow_succ_mem_pow`).

So `e = 0` or `1 - e = 0`.

For the polynomial ring, the composite `R[X] → R[[X]] → R((X))` of
`Polynomial.coeToPowerSeries.ringHom` and `HahnSeries.ofPowerSeries` is an injective ring map.
It sends idempotents to idempotents, and the result for `R((X))` applies.
