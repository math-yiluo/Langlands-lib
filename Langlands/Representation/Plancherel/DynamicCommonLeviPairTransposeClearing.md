# Clearing the poles of an integral by transposition

In Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
Harish-Chandra)*, VI.4.1(ii), printed p. 312 (`waldspurger-2003-plancherel`),
one product of root factors makes the intertwining operators on `σ` and on its
contragredient holomorphic. This module shows how a clearing of the integral
back on the smooth contragredient gives a clearing of the forward integral on
the representation itself. The duality of IV.1 (11) relates the two integrals
at inverse parameters.

## Nondegeneracy and finite representability

- `exists_compactPictureDualPairing_ne_zero_of_form`: let `A` carry an
  invariant positive definite form `b`. A nonzero compact-picture section `φ`
  of `A` pairs nontrivially with the section `k ↦ b(φ(k), ·)` of the smooth
  contragredient. That section is covariant because `b` is invariant
  (`InvariantPositiveForm.toSmoothDual_apply_action`), and it is fixed by the
  open subgroup fixing `φ`. Its duality pairing with `φ` is the Hermitian
  pairing of `φ` with itself, which is nonzero
  (`compactPictureHermitianPairing_self_ne_zero`).
- `exists_bilin_eq_on_fin`: let `s` be a bilinear form with zero left kernel.
  For finitely many vectors `wᵢ` and a linear functional `ℓ`, some `w'`
  satisfies `s(wᵢ, w') = ℓ(wᵢ)` for all `i`. Otherwise the vector
  `(ℓ(wᵢ))ᵢ` lies outside the range of `w' ↦ (s(wᵢ, w'))ᵢ` in `ℂⁿ`. A linear
  form `(xᵢ) ↦ Σ cᵢ xᵢ` vanishing on that range but not on the vector
  (`Submodule.exists_dual_map_eq_bot_of_notMem`) gives `Σ cᵢ wᵢ` in the left
  kernel of `s` with `ℓ(Σ cᵢ wᵢ) ≠ 0`, a contradiction.

## The generic transposition

The setting is a connected reductive group scheme `L` over a nonarchimedean
local field, with regular functions `R` and unramified characters `X`.
`σ(c)` is the regular function `z ↦ c(z⁻¹)` (`unramifiedRegularInversion`).
`unramifiedRegular_sum_smul_val` evaluates a finite combination of regular
functions pointwise.

`exists_transposeClearing_of_adjoint`: let `p` continue a family
`A : V → W` and `q'` a family `B : W' → V'`, and assume that both global
continuation denominators `den(p)` and `den(q')` are nonzero (a continuation
record alone allows a zero denominator when its domain is empty). Let `sV`,
`sW` be bilinear forms with

```text
sW(p(z) v, w') = sV(v, q'(z⁻¹) w')
```

wherever `p` is regular at `z` and `q'` at `z⁻¹`, and let the left kernel of
`sW` be zero. If `c · num(q') = den(q') · N'` with `N'` polynomial, then there
is a polynomial family `N` with `σ(c) · num(p) = den(p) · N`.

Proof. It suffices that `den(p)` divides every scalar test `ℓ(σ(c) num(p) v)`
(`exists_quotient_of_testDivides`). Write `num(p)(z) v = Σ aᵢ(z) wᵢ` and pick
`w'` with `sW(wᵢ, w') = ℓ(wᵢ)`. Then `ℓ(num(p)(z) v) = sW(num(p)(z) v, w')`.
On the dense open set where `p` is regular at `z` and `q'` at `z⁻¹`, the
adjunction and `c q' = N'` give

```text
c(z⁻¹) sW(num(p)(z) v, w') = den(p)(z) · sV(v, N'(z⁻¹) w'),
```

and `z ↦ sV(v, N'(z⁻¹) w')` is a regular function. Both sides are regular
functions that agree on a nonempty open set, so they are equal
(`rationalUnramifiedRegular_eq_zero_of_isOpen`).

## The common-Levi pair

The setting is that of `DynamicCommonLeviPairDual`: `χ` with literal Levi
`M(F)`, cocharacters `ψ`, `ψ'` with that centralizer and trivially
intersecting radicals, reciprocal modular characters on `M(F)`, and `K` in
Iwasawa position and stable under both Levi projections.

- `clearing_of_polePresentation`: if `U · Q · num(pres) = den(pres) · N` for a
  pole presentation `pres` of a continuation with denominator `b₀` and
  numerator `N₀`, then `(U Q) · N₀ = b₀ · N`. Multiply by the denominator of
  `pres`, use the cross identity of the presentation, and cancel that
  denominator, whose nonvanishing set is dense
  (`polynomial_eq_of_regular_smul_eq`).
- `exists_transposeClearing`: let `A` be admissible with an invariant positive
  definite form, `p` a full-domain continuation of the integral from `P(ψ)` to
  `P(ψ')` on `A`, `q'` one of the integral back on `Ǎ`, and `D` a nonempty
  open subset of the forward full domain of `p`. If
  `c · num(q') = den(q') · N'` with `N'` polynomial, there is a polynomial `N`
  with `c(z⁻¹) · num(p)(z) = den(p)(z) · N(z)`. Both denominators are nonzero
  because they do not vanish at a point `y₀ ∈ D` and at `y₀⁻¹`, which lies in
  the reverse full domain on `Ǎ` (`inv_mem_pairFullDomainRegion_contragredient`).
  The adjunction on `D` is `compactFamily_dualAdjunction`, using
  `inv_mem_pairFullDomainRegion_contragredient`. It extends to all regular
  parameters by `continuedOperator_dualAdjoint`. Nondegeneracy comes from the
  invariant form.
