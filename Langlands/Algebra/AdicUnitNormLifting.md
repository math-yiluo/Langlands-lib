# Lifting unit norms along a complete ideal

The module `Langlands.Algebra.AdicUnitNormLifting` proves that norms of units lift from a
quotient `B/I` to `B` when `B` is `I`-adically complete and a trace-one element exists.

## Setting and definitions

`B` is a commutative ring and `s : B ≃+* B` a ring automorphism with `s (s x) = x` for all
`x`. The norm of `w ∈ B` is `s(w) w`; it is `s`-fixed.

- `IsUnitNormSurjective s`: every unit `u` with `s u = u` equals `s(w) w` for a unit `w`.
- `IsUnitNormSurjectiveModulo s I`: every unit `u` with `s u = u` satisfies
  `u - s(w) w ∈ I` for some unit `w`.

## Statements

- `exists_add_eq_one_of_isUnit_sub`: if `τ - s(τ)` is a unit `d`, then `t = τ d⁻¹` satisfies
  `t + s(t) = 1`, because `s(d) = -d`, so `s(d⁻¹) = -d⁻¹` and
  `t + s(t) = (τ - s(τ)) d⁻¹ = 1`.
- `map_mem_pow_of_map_mem`: if `s` maps `I` into `I`, it maps every power `I^n` into `I^n`
  (by `Ideal.map_pow` and monotonicity of powers).
- `isUnitNormSurjective_of_isAdicComplete` (the main theorem): assume `B` is `I`-adically
  complete (`IsAdicComplete I B`), `s` maps `I` into `I`, some `t` satisfies
  `t + s(t) = 1`, and `IsUnitNormSurjectiveModulo s I`. Then `IsUnitNormSurjective s`.

## Proof of the main theorem

Fix an `s`-fixed unit `u`. An approximation of depth `k` is a unit `w` and an `s`-fixed
`a ∈ I^k` with `u = s(w) w (1 + a)`. Elements `1 + x` with `x ∈ I` are units, since
completeness puts `I` in the Jacobson radical (`IsAdicComplete.le_jacobson_bot`).

1. *Depth one.* The hypothesis modulo `I` gives a unit `w` with `u - n ∈ I`, where
   `n = s(w) w`. Then `a = n⁻¹ u - 1 = n⁻¹ (u - n)` lies in `I`, and it is `s`-fixed because
   `n` and `u` are.
2. *From depth `k + 1` to depth `k + 2`.* Put `x = t a ∈ I^(k+1)`. Then `s(x) + x = a`, since
   `s(a) = a` and `t + s(t) = 1`. Let `v = (1 + s(x))(1 + x)`, a unit with `s(v) = v`, and
   put `w' = w (1 + x)` and `a' = v⁻¹ (1 + a) - 1`. Then `s(w') w' = s(w) w v`, so
   `u = s(w') w' (1 + a')`; `a'` is `s`-fixed; and
   `a' = v⁻¹ (1 + a - v) = -v⁻¹ s(x) x ∈ I^(2k+2) ⊆ I^(k+2)`. Moreover
   `w' - w = w x ∈ I^(k+1)`.
3. *Limit.* Iterating from depth one gives units `w_k` (with depths `k + 1`) such that
   `w_n - w_m ∈ I^(m+1)` for `m ≤ n`. Precompleteness gives `L` with `w_n - L ∈ I^n` for
   all `n`. `L` is a unit, being `w_1` plus an element of the Jacobson radical.
4. *Exactness.* Write `L = w_n + e` with `e ∈ I^n`; then `s(e) ∈ I^n`, and
   `s(L) L - u = s(w_n) e + s(e) w_n + s(e) e - s(w_n) w_n a_n ∈ I^n`. Since this holds for
   every `n`, the Hausdorff property gives `s(L) L = u`.

## Origin and use

This is the successive-approximation argument by which, for an unramified extension of
nonarchimedean local fields, every unit of the base is a norm of a unit: surjectivity of the
norm on residue fields gives the first step, and surjectivity of the trace gives the higher
steps. Here the trace hypothesis is the existence of `t` with `t + s(t) = 1`, which serves
every power of `I` at once, and the residue hypothesis is stated for an arbitrary complete
ideal. The statement is derived for the Library in this generality, for commutative rings with
an involution such as the integral centralizer of an element in a unitary group at an
unramified place.
