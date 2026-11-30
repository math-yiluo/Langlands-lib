# Inertia of the valuation on the separable generic closure of an end field

Let `k` be a finite field, `K = endField k` the henselian end field
(`Langlands.Correspondence.Laumon.Traits`) with uniformizer `t`, and `Ω = endGenericClosure k`
its separable closure. To extend over the origin a cover of `𝔾_m` over a finite extension `k'` of
`k`, after a Kummer and constant-extension map (Katz 1986, Lemma (1.3.2), p. 75, and the proof of
(1.4.1), p. 77), the theorem `exists_pullback_gmToSpecPolynomial_iso`
(`Langlands.Correspondence.Laumon.ExtendOverOrigin`) asks for the triviality of the action of an
inertia group defined by a maximal ideal of the integral closure of the image of `k'[X]` in a
separably closed field, while the Library's conditions at an end are stated in the Galois group
of `Ω` over `K`, whose inertia group consists of the automorphisms fixing `endUnramifiedField k`.
The module
`Langlands.Correspondence.Laumon.EndInertiaBridge` proves that every element of the first
inertia group is given by an element of the second, when `Ω` is made an extension of the function field of the affine line
over `k'` by a homomorphism `c : k' → Ω` extending the constants and an `n`-th root `ϖ` of `t`,
`n ≥ 1`, and the maximal ideal is the one cut out by the valuation of `Ω`
(`valuationIdeal`, `Langlands.Correspondence.Laumon.PolynomialValuationInertia`). The statements
are derived for this purpose; the proofs follow no particular source.

## Statements for a valued field `Ω`

In this part `k` is a field, `Ω` a field and `v` a valuation on `Ω` with values in `ℝ≥0`. Write
`ι = endChartCoordinate k .zero : k[X] → endRing k` (`X ↦ t`) and `τ = endUniformizer k .zero`.

- `exists_endRing_eq_endChartCoordinate_add`: for `a : endRing k` and `m : ℕ` there are
  `P : k[X]` and `b : endRing k` with `a = ι P + τ ^ m * b`.
- `ringEquiv_endRing_eq`: let `j : endRing k →+* Ω` with `v (j a) ≤ 1` for all `a` and
  `v (j τ) < 1`, and let `σ` be a ring automorphism of `Ω` with `σ (j (ι P)) = j (ι P)` for all
  `P` and `v (σ x) ≤ 1` whenever `v x ≤ 1`. Then `σ (j a) = j a` for every `a : endRing k`.
- `ringEquiv_endField_eq`: the same for a homomorphism `jK : endField k →+* Ω`, with the
  hypotheses on its restriction to `endRing k`: then `σ (jK z) = jK z` for every `z : endField k`.
- `ringEquiv_eq_of_isIntegralElem`: let `κ : k →+* Ω` be such that every nonzero `a : Ω` integral
  over `κ` (`κ.IsIntegralElem a`) has `v a = 1`, and let `σ` be a ring automorphism of `Ω` with
  `σ (κ c) = κ c` for all `c` and `v (σ a - a) < 1` for every `a` integral over `κ`. Then
  `σ a = a` for every `a` integral over `κ`.

Let moreover `k'` be a field in the universe of `k` with an algebra structure over `k`,
`jK : endField k →+* Ω`, `c : k' →+* Ω`, `ϖ : Ω` and `n : ℕ`. The hypothesis `hck` says that
`c (algebraMap k k' a)` is the image under `jK` of the constant `a`, for `a : k`, and `hϖ` that
`ϖ ^ n = jK τ`.

- `expandConstantHom k k' n : k[X] →+* k'[X]`: the coefficients are mapped to `k'` and `X` goes
  to `X ^ n` (`Polynomial.expand` after `Polynomial.mapRingHom`).
- `comp_endChartCoordinate_eq`: under `hck` and `hϖ`, the homomorphism `P ↦ jK (ι P)` is
  `(eval₂RingHom c ϖ).comp (expandConstantHom k k' n)`.
- `valuation_eq_one_of_isAlgebraic`: if `k'` is algebraic over `k`, `hck` holds and every
  nonzero element of `Ω` integral over the constants `k → Ω` has valuation `1`, then
  `v (c a) = 1` for every `a ≠ 0` in `k'`.
- `valuation_lt_one_of_pow_eq`: if `ϖ ^ n = t` and `v t < 1` then `v ϖ < 1`.
- `eval₂RingHom_injective_of_valuation`: if `v (c a) = 1` for `a ≠ 0`, `v ϖ < 1` and `ϖ ≠ 0`,
  then `eval₂RingHom c ϖ : k'[X] →+* Ω` is injective.
- `exists_separable_map_eval₂RingHom`: under `hck` and `hϖ`, if `x : Ω` is a root of a separable
  polynomial over `RatFunc k` (through `jK`), then `x` is a root of a polynomial `f` over `k'[X]`
  (through `eval₂RingHom c ϖ`) such that `f.map (eval₂RingHom c ϖ)` is separable.
- `ringEquiv_eq_of_inertia`: assume `k'` algebraic over `k`; `v (jK a) ≤ 1` for `a : endRing k`;
  `v (jK τ) < 1`; every nonzero element of `Ω` integral over the constants has valuation `1`;
  `hck`; `n ≠ 0`; `hϖ`; and every element of `Ω` is a root of a separable polynomial over
  `RatFunc k`. Let `σ` be a ring automorphism of `Ω` with `σ (φ h) = φ h` for all `h : k'[X]`,
  where `φ = eval₂RingHom c ϖ`, and `v (σ b - b) < 1` for every `b` integral over `φ.range`.
  Then `σ (jK z) = jK z` for every `z : endField k`, and `σ a = a` for every `a : Ω` integral
  over the constants.

## Statements for the separable generic closure

Here `k` is a finite field and `Ω = endGenericClosure k`.

- `endClosureValuation k : Valuation (endGenericClosure k) ℝ≥0`: the restriction to `Ω` of the
  Library's `closureValuation (LaurentSeries k) (SeparableClosure (LaurentSeries k))`
  (`endClosureValuation_apply`).
- `endClosureValuation_endRing_le_one`: the image of every element of `endRing k` has valuation
  at most `1`.
- `endClosureValuation_endUniformizer_lt_one`: the image of `τ` has valuation less than `1`.
- `endClosureValuation_eq_one_of_mem_endConstants`: a nonzero element of `endConstants k` has
  valuation `1`.
- `exists_separable_eval₂_ratFunc` (for every field `k`): every element of `Ω` is a root of a
  separable polynomial over `RatFunc k`.
- `exists_mem_fixingSubgroup_endUnramifiedField_of_inertia`: let `k'` be an algebraic extension
  of `k` (a field in the universe of `k`), `c : k' →+* Ω` with `c (algebraMap k k' a)` the
  constant `a` for `a : k`, `ϖ : Ω` with `ϖ ^ n = t` for some `n ≠ 0`, and `φ = eval₂RingHom c ϖ`.
  Let `σ` be a ring automorphism of `Ω` with `σ (φ h) = φ h` for all `h` and
  `endClosureValuation k (σ b - b) < 1` for every `b` integral over `φ` (`φ.IsIntegralElem b`).
  Then there is `τ` in `(endUnramifiedField k).fixingSubgroup`, a subgroup of the Galois group
  of `Ω` over `endField k`, with `τ x = σ x` for all `x`.

## Proofs

- `exists_endRing_eq_endChartCoordinate_add`: by induction on `m`. If `a = ι P + τ ^ m * b` and
  `r` is the residue of `b`, then `b - ι (C r)` has residue `0`
  (`endResidue_sub_endChartCoordinate_C`), so it is divisible by `τ`, divisibility in the end
  ring being divisibility of power series (`endRing_dvd_iff`); with `b = ι (C r) + τ * y` one
  gets `a = ι (P + X ^ m * C r) + τ ^ (m + 1) * y`.
- `ringEquiv_endRing_eq`: if `σ (j a) ≠ j a`, the valuation of the difference is positive, and
  `v (j τ) ^ m` is smaller than it for some `m`, the values being real. Writing
  `a = ι P + τ ^ m * b`, the difference is `j τ ^ m * (σ (j b) - j b)` because `σ` fixes `j (ι P)`
  and `j τ = j (ι X)`; and `v (σ (j b) - j b) ≤ 1` because `σ` preserves the valuation ring. This
  is a contradiction.
- `ringEquiv_endField_eq`: an element `z` of the end field satisfies `t ^ M * z ∈ endRing k` for
  some `M` (`exists_pow_mul_mem_endRing`); apply the previous statement to this element and to
  `τ`, and cancel `jK τ ^ M ≠ 0`.
- `ringEquiv_eq_of_isIntegralElem`: `σ a` is integral over `κ` because `σ ∘ κ = κ`, so `σ a - a`
  is integral over `κ`; if it were nonzero its valuation would be `1`.
- `comp_endChartCoordinate_eq`: two homomorphisms from `k[X]` that agree on the constants (by
  `hck`) and on `X` (by `hϖ`).
- `valuation_eq_one_of_isAlgebraic`: `c a` is integral over the constants, being the image of an
  element integral over `k`, and it is not zero.
- `valuation_lt_one_of_pow_eq`: otherwise `1 ≤ (v ϖ) ^ n = v t`.
- `eval₂RingHom_injective_of_valuation`: a nonzero `h` is `X ^ i * h'` with `h'` not divisible by
  `X`; the value of `h'` has valuation `1` (`valuation_eval₂RingHom_eq_one`) and `ϖ ^ i ≠ 0`.
- `exists_separable_map_eval₂RingHom`: let `g` be separable over `RatFunc k` with root `x`, and
  let `f₀` over `k[X]` be `g` with denominators cleared
  (`IsLocalization.integerNormalization_spec`): `f₀ = b • g` over `RatFunc k`, `b ≠ 0`. Its image
  over `Ω` is a nonzero constant times the image of `g`, hence separable, and vanishes at `x`.
  By `comp_endChartCoordinate_eq` and `subtype_comp_endChartCoordinate`, the homomorphism
  `k[X] → RatFunc k → Ω` is `(eval₂RingHom c ϖ) ∘ expandConstantHom k k' n`, so
  `f = f₀.map (expandConstantHom k k' n)` has the required properties.
- `ringEquiv_eq_of_inertia`: the hypotheses of `valuation_apply_le_one_of_inertia` hold by the
  four previous statements, so `σ` preserves the valuation ring. It fixes `jK (ι P)` by
  `comp_endChartCoordinate_eq`, so `ringEquiv_endField_eq` gives the first assertion. For the
  second, an element integral over the constants is integral over `φ.range` (the constants
  factor through `φ`), so it is moved by an element of valuation less than `1`, and
  `ringEquiv_eq_of_isIntegralElem` applies.
- `endClosureValuation_endRing_le_one`: an element of the end ring is a power series; power
  series have valuation at most `1` for the valuation of `LaurentSeries k`
  (`LaurentSeries.val_le_one_iff_eq_coe`), which `closureValuation` extends.
- `endClosureValuation_endUniformizer_lt_one` is `closureUniformizer_lt_one`
  (`Langlands.Correspondence.Laumon.CompletionWildInertia`).
- `endClosureValuation_eq_one_of_mem_endConstants`: a nonzero constant is a root of unity
  (`endConstants_pow_eq_one`, `Langlands.Correspondence.Laumon.CompletionConstants`).
- `exists_separable_eval₂_ratFunc`: `Ω` is separable over `endField k`, which is separable over
  `RatFunc k` (`isSeparable_endField`); take the minimal polynomial over `RatFunc k`.
- `exists_mem_fixingSubgroup_endUnramifiedField_of_inertia`: `ringEquiv_eq_of_inertia` for
  `v = endClosureValuation k` and `jK` the inclusion of `endField k` shows that `σ` fixes
  `endField k`, so it is an automorphism `τ` over `endField k`, and that it fixes `endConstants k`,
  whose elements are the elements integral over the constants; an automorphism fixing the
  constants fixes `endUnramifiedField k` (`mem_fixingSubgroup_endUnramifiedField_iff`).
