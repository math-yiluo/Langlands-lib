# The Artin–Schreier equation in power series

Let `p` be a prime and `R` a commutative ring in which `p` vanishes, `(p : R) = 0`. The module
`Langlands.RingTheory.PowerSeriesArtinSchreier` proves that for every `g ∈ R⟦X⟧` with zero
constant term the Artin–Schreier equation `f ^ p − f = g` has exactly one solution `f` with zero
constant term. Nothing is assumed of `R` beyond `(p : R) = 0`: it may be the zero ring and it may
have nilpotents, where Frobenius kills coefficients.

## Declarations

All declarations are in the namespace `Langlands.ArtinSchreier`.

- `powerSeriesSolutionCoeff p g : ℕ → R`, for a sequence `g : ℕ → R`, is defined by well-founded
  recursion: `c₀ = 0` and `c_{n+1} = (if 1 < p ∧ p ∣ n + 1 then c_{(n+1)/p} ^ p else 0) − g (n + 1)`.
  The recursive call is at `(n + 1) / p < n + 1`, which holds because `1 < p` in that branch.
  The definition takes no primality hypothesis.
- `powerSeriesSolutionCoeff_zero` is `c₀ = 0`. `powerSeriesSolutionCoeff_succ` gives the
  recursion with the condition `p ∣ n + 1` alone, under `[Fact p.Prime]`.
- `coeff_pow_char`: in a ring with `[ExpChar R p]`, the `n`-th coefficient of `f ^ p` is
  `(coeff (n / p) f) ^ p` if `p ∣ n` and `0` otherwise.
- `exists_pow_sub_eq`: if `(p : R) = 0` and `constantCoeff g = 0`, there is `f` with
  `constantCoeff f = 0` and `f ^ p − f = g`.
- `eq_zero_of_pow_eq_self`: if `(p : R) = 0`, `constantCoeff f = 0` and `f ^ p = f`, then
  `f = 0`.
- `existsUnique_pow_sub_eq`: the solution of `exists_pow_sub_eq` is unique among power series
  with zero constant term.

## Proofs

`coeff_pow_char` rewrites `f ^ p` with Mathlib's `PowerSeries.map_frobenius_expand`,
`(expand p f).map (frobenius R p) = f ^ p`. It then reads off the coefficients with
`PowerSeries.coeff_map` and `PowerSeries.coeff_expand`.

`exists_pow_sub_eq` first treats the zero ring, where every power series is `0`. Otherwise
`CharP R p` follows from `(p : R) = 0` (`CharP.charP_iff_prime_eq_zero`), so `ExpChar R p`
holds. The solution is `f = PowerSeries.mk (powerSeriesSolutionCoeff p (fun n ↦ coeff n g))`.
By `coeff_pow_char`, the `n`-th coefficient of `f ^ p − f` is
`(if p ∣ n then c_{n/p} ^ p else 0) − cₙ`. For `n = 0` this is `0 ^ p − 0 = 0 = coeff 0 g`. For
`n ≥ 1` it is `gₙ` by `powerSeriesSolutionCoeff_succ`.

`eq_zero_of_pow_eq_self` shows `coeff n f = 0` by strong induction on `n`. The case `n = 0` is
the hypothesis on the constant term. For `n ≥ 1`, write `coeff n f = coeff n (f ^ p)` and apply
`coeff_pow_char`. This coefficient is `0` if `p ∤ n`, and `(coeff (n / p) f) ^ p = 0 ^ p = 0`
by induction if `p ∣ n`, since `n / p < n`.

`existsUnique_pow_sub_eq` uses that `x ↦ x ^ p` is additive on `R⟦X⟧`, where `p` vanishes too
(`add_pow_char`; the zero ring is again treated separately). Two solutions `f`, `f'` therefore
give `(f' − f) ^ p = f' − f`, and `f' − f` has zero constant term. Then
`eq_zero_of_pow_eq_self` gives `f' = f`.

## Provenance

This is the explicit form of the step "`F` is `T⁻¹`-topologically nilpotent on `T⁻¹R[[T⁻¹]]`,
therefore `℘ = 1 − F` is bijective on `T⁻¹R[[T⁻¹]]`" in Katz, (1.4.5), p. 80, with `X` in the
role of `T⁻¹`. Katz's `℘ = 1 − F` is the negative of `f ↦ f ^ p − f`, so the two maps have the
same bijectivity. Topological nilpotence lets the series `Σ_{m ≥ 0} Fᵐ` invert `1 − F`. The
Lean proof does not sum this series. It computes the coefficients recursively. The constant
coefficient is set to zero. At a positive index `n` divisible by `p`, the recursion calls the
strictly smaller positive index `n / p`. At a positive index `n` with `p ∤ n` it returns `−gₙ`
directly. So the calls starting from a positive index `n` run through `n, n / p, n / p², …`
and stop at the first index of this chain that `p` does not divide.

- Katz, *Local-to-global extensions of representations of fundamental groups*,
  `katz-1986-local-to-global-extensions`, SHA-256
  `de5a870ed52f6b0c66235cb4a5e6a3c4158b89ea8bd7f77f977b63d95694057b`,
  (1.4.5), p. 80. [Published article](https://www.numdam.org/item/10.5802/aif.1069.pdf)

## Dependencies

The module imports only `Mathlib.RingTheory.PowerSeries.Expand` and `Mathlib.Algebra.CharP.Basic`.
The module `Langlands.Correspondence.Laumon.ArtinSchreierLaurentPolynomialProof` uses
`exists_pow_sub_eq` for the surjectivity in Katz's comparison of Artin–Schreier quotients of
`R[T]` and `R((T⁻¹))`. [The comparison](../Correspondence/Laumon/ArtinSchreierLaurentPolynomialProof.md)
