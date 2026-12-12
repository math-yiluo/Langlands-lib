# Continuity of ring homomorphisms between nonarchimedean local fields

Module `Langlands.LocalField.RingHomContinuity` (namespace `Langlands.LocalFieldRingHom`).

## Statement

Let `K` and `L` be nonarchimedean local fields in Mathlib's sense
(`[Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]`, and the
same for `L`). Then:

- `continuous_ringHom (f : K →+* L) : Continuous f` — every ring homomorphism is continuous;
  accordingly the definition `toContinuousMap f : C(K, L)` bundles `f` with this continuity
  (`toContinuousMap_apply` : `toContinuousMap f x = f x`);
- `valuation_map_lt_one f : valuation K x < 1 → valuation L (f x) < 1` — it maps the maximal
  ideal into the maximal ideal;
- `valuation_le_one_of_map f : valuation L (f x) ≤ 1 → valuation K x ≤ 1` — it reflects the
  valuation ring.

For finite products of nonarchimedean local fields, `B : J → Type*` with `J` finite and
`B' : J' → Type*`:

- `exists_eq_comp_eval g` — a ring homomorphism `g : (∀ j, B j) →+* B'` to a field factors as
  `g x = g' (x j)` for some coordinate `j` and some `g' : B j →+* B'` (this holds for any
  finite product of fields);
- `continuous_ringHom_pi (ρ : (∀ j, B j) →+* (∀ k, B' k)) : Continuous ρ`;
- `valuation_le_one_of_injective_pi ρ hρ h j` — if `ρ` is injective and every coordinate of
  `ρ x` lies in its valuation ring, then so does every coordinate of `x`.

No topology on the homomorphism is assumed: continuity is automatic. This is the familiar
fact that a field embedding of local fields is continuous because it carries the valuation
ring into the valuation ring; it is used, for example, to see that the inclusion of the base
field of an étale algebra into each factor is continuous when the algebra structure is given
abstractly.

## Proof

The route is purely algebraic and does not use any classification of local fields.

1. `exists_natCast_valuation_eq_one`: one of `2`, `3` is a unit for the valuation of `K`,
   since `3 - 2 = 1` and the valuation is nonarchimedean.
2. `exists_pow_eq_of_valuation_sub_one_lt_one` (Hensel's lemma for `X ^ m - u`): if
   `valuation K (u - 1) < 1` and `m` is a unit, then `u` is an `m`-th power. The valuation ring
   of `K` is Henselian (a `HenselianRing` instance found by Mathlib's instance search, using
   the completeness of `K`), `1` is an approximate root and the derivative `m` is a unit.
3. `valuation_eq_one_of_forall_exists_pow_eq`: in `L`, a nonzero element that is an
   `ℓ ^ n`-th power for every `n` (with `ℓ ≥ 2`) has valuation one, because its integer
   valuation (through `IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt`) is divisible by
   every `ℓ ^ n`.
4. `valuation_map_one_add`: with `ℓ` from step 1, a principal unit `1 + x` of `K` has
   `ℓ ^ n`-th roots for all `n` by step 2, hence so does `f (1 + x)`, which therefore has
   valuation one by step 3.
5. `valuation_map_lt_one`: if `valuation K x < 1` but `valuation L (f x) ≥ 1`, then either
   `valuation L (f x) > 1`, and `1 + f x = f (1 + x)` has valuation `> 1`, contradicting step 4;
   or `f x` is a unit of the valuation ring of `L`, and with `q` the size of the residue field
   of `L`, `f x ^ (q - 1) ≡ 1` modulo the maximal ideal, so `f (1 - x ^ (q - 1))` lies in the
   maximal ideal, again contradicting step 4.
6. `continuous_ringHom`: for a uniformizer-like `ϖ` with `valuation K ϖ < 1`, step 5 gives
   `valuation L (f ϖ) < 1`; `exists_pow_lt` produces `N` with `valuation L (f ϖ) ^ N` below a
   prescribed radius, and step 5 applied to `x / ϖ ^ N` shows that `f` maps the ball of radius
   `valuation K ϖ ^ N` into that radius. Continuity at zero of the additive homomorphism gives
   continuity.
7. `valuation_le_one_of_map`: apply step 5 to `x⁻¹`.
8. `exists_eq_comp_eval`: the images of the idempotents `Pi.single j 1` are idempotents of a
   field, hence `0` or `1`; they sum to `1`, so one of them, at `j`, is `1`, and then
   `g x = g (x * Pi.single j 1) = g (Pi.single j (x j))`.
9. `continuous_ringHom_pi` and `valuation_le_one_of_injective_pi` follow from steps 6–8 applied
   to each coordinate `ρ x k`; for the latter, injectivity forces some coordinate `k` of `ρ` to
   factor through the coordinate `j` (otherwise `ρ (Pi.single j 1) = 0`).
