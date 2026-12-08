# Prescribed orders outside `S` when the ring of `S`-integers is principal

Module `Langlands.Global.Arithmetic.SIntegerUniformizers`, name space
`Langlands.Global.Arithmetic.SIntegerUniformizers`. It imports only Mathlib.

Let `R` be a Dedekind domain with fraction field `K`, and `S` a set of height-one primes of `R`
(Mathlib's `IsDedekindDomain.HeightOneSpectrum R`). The ring of `S`-integers is Mathlib's
`S.integer K`, the elements of `K` with `v`-adic valuation at most one at every `v ∉ S`. Valuations
are Mathlib's `v.valuation K`, with values in `ℤᵐ⁰`, normalized so that a uniformizer has valuation
`exp (-1)`.

If `S.integer K` is a principal ideal ring, the orders of an element of `Kˣ` at the primes outside
`S` can be prescribed arbitrarily, with finite support. In the language of ideals: every divisor
supported outside `S` is the divisor outside `S` of an element of `K`. The module argues directly
with one ideal of `S.integer K` for each prime outside `S`.

## Main declarations

```lean
def placeIdeal (S : Set (HeightOneSpectrum R)) (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (v : HeightOneSpectrum R) (hv : v ∉ S) : Ideal (S.integer K)

theorem mem_placeIdeal_iff {v : HeightOneSpectrum R} (hv : v ∉ S) (x : S.integer K) :
    x ∈ placeIdeal S K v hv ↔ v.valuation K (x : K) < 1

theorem exists_sUniformizer (hS : IsPrincipalIdealRing (S.integer K))
    {v : HeightOneSpectrum R} (hv : v ∉ S) :
    ∃ π : K, v.valuation K π = exp (-1) ∧ ∀ w ∉ S, w ≠ v → w.valuation K π = 1

theorem exists_valuation_eq_exp (hS : IsPrincipalIdealRing (S.integer K))
    (d : HeightOneSpectrum R →₀ ℤ) :
    ∃ x : Kˣ, ∀ w ∉ S, w.valuation K (x : K) = exp (d w)
```

Here `R` and `K` are implicit with the instances `[CommRing R] [IsDedekindDomain R] [Field K]
[Algebra R K] [IsFractionRing R K]`, and `S : Set (HeightOneSpectrum R)` is implicit in the three
theorems. `exp` is `WithZero.exp : ℤ → ℤᵐ⁰`. The elements of `w.asIdeal` have valuation `< 1`, so
an element of `K` of `w`-adic order `k` in the additive sense has valuation `exp (-k)`; the
condition `w.valuation K x = exp (d w)` thus says that `x` has order `-(d w)` at `w`.

- `placeIdeal S K v hv` is the ideal of `S.integer K` of the elements of `v`-adic valuation `< 1`.
  It is closed under addition by the ultrametric inequality, and under multiplication by
  `S`-integers because these have valuation `≤ 1` at `v ∉ S` (`Set.integer_valuation_le_one`).
- `exists_sUniformizer`: an element of `v`-adic valuation `exp (-1)` that is a unit at every other
  prime outside `S`.
- `exists_valuation_eq_exp`: an element of `Kˣ` with valuation `exp (d w)` at every prime `w`
  outside `S`.

## Proofs

`exists_sUniformizer`. Let `g` generate `placeIdeal S K v hv`; every element of the ideal is
`c * g` with `c` an `S`-integer. The element `g` lies in the ideal, so its valuation at `v` is
`< 1`.

- *Order one at `v`.* Mathlib's `valuation_exists_uniformizer'` gives `ϖ ∈ R` of valuation
  `exp (-1)` at `v`. It is an `S`-integer in the ideal, so `ϖ = c * g`, and
  `exp (-1) = v(c) v(g) ≤ v(g)` because `v(c) ≤ 1`. Hence `v(g) ≠ 0` and, writing
  `v(g) = exp m` (`WithZero.exp_log`), `-1 ≤ m < 0`, so `m = -1`.
- *Unit at every other `w ∉ S`.* The valuation of `g` at `w` is `≤ 1` because `g` is an
  `S`-integer. Suppose it is `< 1`. The primes `v ≠ w` are maximal, so `v.asIdeal ⊄ w.asIdeal`;
  take `z ∈ v.asIdeal` with `z ∉ w.asIdeal`. Then `z` lies in the ideal, `z = c * g`, and
  `w(z) = w(c) w(g) < 1`, while `w(z) = 1` because `z ∉ w.asIdeal`
  (`valuation_le_one`, `valuation_lt_one_iff_mem`). This is a contradiction.

`exists_valuation_eq_exp`. Choose for every `v ∉ S` a unit `π_v` as in `exists_sUniformizer`
(and `π_v = 1` for `v ∈ S`), and put `x = ∏ π_v ^ (-(d v))` over the `v ∉ S` in the support of
`d`. At `w ∉ S` the factor of index `v ≠ w` has valuation one, so the valuation of `x` is
`exp (-1) ^ (-(d w)) = exp (d w)` if `w` is in the support, and `1 = exp 0 = exp (d w)` otherwise
(`Finset.prod_eq_single`, `Finset.prod_eq_one`, `WithZero.exp_zsmul`).
