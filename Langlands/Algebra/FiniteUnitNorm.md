# Unit norms in finite rings and in complete rings with finite residue ring

The module `Langlands.Algebra.FiniteUnitNorm` proves that, for a commutative ring with an
involutive automorphism `s` and an element `τ` such that `τ - s(τ)` is a unit, every `s`-fixed
unit is a norm `s(w) w` of a unit, first for finite rings and then for rings complete along an
`s`-stable ideal with finite quotient. The second statement combines the first with the lifting
theorem `isUnitNormSurjective_of_isAdicComplete` of
[`AdicUnitNormLifting`](AdicUnitNormLifting.md), whose predicates `IsUnitNormSurjective` and
`IsUnitNormSurjectiveModulo` it uses.

## Finite rings

`R` is a commutative ring and `s : R ≃+* R` a ring automorphism with `s (s x) = x` for all `x`.

- `unitNormHom s : Rˣ →* Rˣ` is the norm `w ↦ s(w) w`, defined as the product of the
  homomorphisms `Units.map s` and the identity; `unitNormHom_val` computes its value in `R`.
- `unitQuotientHom s : Rˣ →* Rˣ` is `v ↦ v s(v)⁻¹`, the quotient of the identity by
  `Units.map s`. `unitQuotientHom_mem_ker_iff`: `v` lies in its kernel exactly when
  `s(v) = v`.

The remaining statements assume that `R` is finite.

- `exists_isUnit_add_mul_map`: if `τ - s(τ)` is a unit and `w` is a unit, there is `y ∈ R`
  with `y + w s(y)` a unit.
- `mem_range_unitQuotientHom` (Hilbert's Theorem 90): if moreover `w` is a unit with
  `s(w) w = 1`, then `w = v s(v)⁻¹` for a unit `v`.
- `isUnitNormSurjective_of_finite`: if `τ - s(τ)` is a unit for some `τ`, then
  `IsUnitNormSurjective s`: every unit `u` with `s(u) = u` equals `s(w) w` for a unit `w`.

### Proofs

*The element `y`.* A finite ring has finitely many ideals, so finitely many maximal ideals,
and distinct maximal ideals are coprime. The automorphism `s` permutes the maximal ideals by
`m ↦ s⁻¹(m)` (the `comap` along `s`), and this permutation is an involution because `s` is.
Number the maximal ideals (`Fintype.equivFin`) and prescribe a residue `c(m)` for each:

- if `s⁻¹(m) = m`, then `c(m) = τ` when `1 + w ∈ m`, and `c(m) = 1` otherwise;
- if `s⁻¹(m) ≠ m`, then `c(m) = 1` when `m` has the smaller number of the pair
  `{m, s⁻¹(m)}`, and `c(m) = 0` otherwise.

The Chinese remainder theorem (`Ideal.exists_forall_sub_mem_ideal`) gives `y` with
`y - c(m) ∈ m` for every maximal ideal `m`. Applied to `s⁻¹(m)`, this says
`s(y - c(s⁻¹(m))) ∈ m`. Suppose `y + w s(y)` is not a unit; then it lies in a maximal ideal
`m`.

- If `s⁻¹(m) = m`, then `y - c(m)` and `s(y - c(m))` lie in `m`, hence so does
  `c(m) + w s(c(m))`. When `1 + w ∈ m`, `c(m) = τ` and
  `τ (1 + w) - (τ + w s(τ)) = w (τ - s(τ))` lies in `m`, which is impossible for a unit.
  Otherwise `c(m) = 1` and `c(m) + w s(c(m)) = 1 + w ∉ m`.
- If `s⁻¹(m) ≠ m` and `c(m) = 1`, `c(s⁻¹(m)) = 0`, then `y - 1 ∈ m` and `s(y) ∈ m`, so
  `1 = (y + w s(y)) - (y - 1) - w s(y) ∈ m`. If `c(m) = 0`, `c(s⁻¹(m)) = 1`, then `y ∈ m` and
  `s(y) - 1 ∈ m`, so `w = (y + w s(y)) - y - w (s(y) - 1) ∈ m`. Both are impossible.

*Hilbert's Theorem 90.* Put `v = y + w s(y)`. Using `s(s(y)) = y` and `s(w) w = 1`,
`w s(v) = w s(y) + w s(w) y = w s(y) + y = v`, so `w = v s(v)⁻¹`.

*Counting.* Write `N = unitNormHom s` and `Q = unitQuotientHom s`. Norms are `s`-fixed, so
`range N ≤ ker Q`. Since `N(s(v)) = N(v)`, `N(v s(v)⁻¹) = 1`, so `range Q ≤ ker N`, and
Hilbert's Theorem 90 gives `ker N = range Q`. The unit group is finite, and
`|ker N| |range N| = |Rˣ| = |ker Q| |range Q|` (`Subgroup.card_ker_mul_card_range`), so
`|range N| = |ker Q|`. With `range N ≤ ker Q` this gives `range N = ker Q`
(`Subgroup.eq_of_le_of_card_ge`): every `s`-fixed unit is a norm.

No reducedness or field hypothesis is needed; the hypothesis on `τ` is used only at the
`s`-stable maximal ideals.

## Complete rings with finite residue ring

`B` is a commutative ring, `s : B ≃+* B` an automorphism with `s (s x) = x`, and `I` an ideal
with `s(x) ∈ I` for every `x ∈ I`.

- `eq_map_of_map_mem`: then `I` equals its image `I.map s` (one inclusion is the hypothesis,
  the other applies it to `s(x)` and uses `s(s(x)) = x`).
- `quotientInvolution s I hs hI : (B ⧸ I) ≃+* (B ⧸ I)` is the automorphism induced by `s`
  (`Ideal.quotientEquiv`); `quotientInvolution_mk` says it sends the class of `x` to the
  class of `s(x)`, and `quotientInvolution_involutive` says it is an involution.
- `isUnitNormSurjectiveModulo_of_quotient`: if `I` lies in the Jacobson radical of `B` and
  every fixed unit of `B ⧸ I` is a norm for the induced involution, then
  `IsUnitNormSurjectiveModulo s I`. Given a fixed unit `u`, its class is fixed, so it is
  `s(w̄) w̄` for a unit `w̄` of `B ⧸ I`. Lift `w̄` to `w₀` and `w̄⁻¹` to `w₁`; then
  `w₀ w₁ - 1 ∈ I`, so `w₀ w₁` is a unit (an element of the Jacobson radical plus one), hence
  `w₀` is a unit, and `u - s(w₀) w₀ ∈ I`.
- `isUnitNormSurjective_of_isAdicComplete_of_finite` (the main theorem): if `B` is
  `I`-adically complete (`IsAdicComplete I B`), `B ⧸ I` is finite, and `τ - s(τ)` is a unit
  for some `τ ∈ B`, then `IsUnitNormSurjective s`. Completeness puts `I` in the Jacobson
  radical (`IsAdicComplete.le_jacobson_bot`). The class of `τ` satisfies the hypothesis of
  `isUnitNormSurjective_of_finite` in `B ⧸ I`, so fixed units are norms modulo `I`;
  `exists_add_eq_one_of_isUnit_sub` gives `t` with `t + s(t) = 1`; and the lifting theorem
  `isUnitNormSurjective_of_isAdicComplete` concludes.

## Origin and use

For an unramified quadratic extension `L/K` of nonarchimedean local fields, every unit of `K`
is the norm of a unit of `L` (Serre, *Local Fields*, Chapter V, §2, Proposition 3 b), its
Corollary and Remark 1, printed p. 82): the norm is surjective on the units of the residue
fields, and successive approximation lifts this. The module proves a ring-theoretic form of
this statement that applies to rings that are not fields and not domains. The finite case
replaces the surjectivity of the norm of finite fields by Hilbert's Theorem 90 together with
a counting argument; the element `y + w s(y)` is Artin's element from the classical proof of
Hilbert's Theorem 90 for cyclic field extensions, with the Chinese remainder theorem in place
of the independence of characters. These arguments are derived for the Library.

The intended application is the integral centralizer `B = Z(γ) ∩ M_n(O)` of a unitary element
`γ` with separable integral characteristic polynomial, at a place where the hermitian
structure comes from an unramified quadratic extension `F/F₀` with valuation ring `O`. There
`I = π B` for a uniformizer `π` of `F₀`, `B ⧸ I` is finite, and `τ` can be taken to be a scalar
in `O` whose residue class does not lie in the residue field of `F₀`, so that `τ - c(τ)` is a
unit. These application steps are not part of this module.
