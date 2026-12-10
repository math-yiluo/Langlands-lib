# Weil's theorem for the Frobenius of an abelian variety over a finite field: proof

`Langlands.AbelianVariety.abelianVarietyFrobeniusWeil` proves
`Langlands.AbelianVariety.AbelianVarietyFrobeniusWeilStatement.{u}` from the module
`Langlands.AbelianVariety.FiniteField.FrobeniusWeilStatement`:

```lean
theorem abelianVarietyFrobeniusWeil : AbelianVarietyFrobeniusWeilStatement.{u}
```

So: let `k` be a finite field with `q = Nat.card k` elements, `A` an abelian variety over
`k`, and `frobenius0 A ∈ End⁰(A)` its `q`-power Frobenius. Every complex root `z` of
`minpoly ℚ (frobenius0 A)` is an algebraic integer, and all its conjugates have absolute
value `q^{1/2}` (`IsWeilQNumber q z`).

The proof is Mumford's (*Abelian Varieties*, 2nd ed., 1974, §21, printed pp. 192 and
203–206). The Rosati involution `†` of a polarization is positive, and the Frobenius `π`
satisfies `π^† = q π⁻¹`. Hence `π` is a similitude of multiplier `q` for a positive
definite form, and its eigenvalues have absolute value `q^{1/2}`. The positivity is proved
over an algebraic closure, so everything is moved there first.

## Supporting modules

The proof uses four general modules in `Langlands/AbelianVariety/`:

- `Langlands.AbelianVariety.RosatiTracePositivity`: positivity of the Rosati involution over
  an algebraically closed field of any characteristic, for the trace on the rational
  `ℓ`-adic Tate module at a prime `ℓ` invertible in the field
  (`RosatiTrace.trace_involution_mul_self_pos`).
- `Langlands.AbelianVariety.MumfordPullbackRelation`: if `[f^* L] = n [L]` for the line
  bundle `L` of a polarization `λ = φ_L`, then `f^† f = n`, and `f^† = n f⁻¹` when `n ≠ 0`
  and `f` is integral (`involution_mul_self_eq_natCast`, `involution_eq_smul_inverse`).
- `Langlands.AbelianVariety.FrobeniusLineBundle`: the absolute `p^n`-Frobenius `F` satisfies
  `F^* L ≅ L^{⊗ p^n}` (`nonempty_pullback_iterateFrobenius_iso`).
- `Langlands.AbelianVariety.PositiveFormSimilitude`: the linear algebra. If `σ` reverses
  products, `t(σ a · a)` is a positive rational for `a ≠ 0`, `π` is integral and
  `σ π · π = q`, then every complex root of `minpoly ℚ π` has `|z|² = q`
  (`normSq_eq_of_involution_mul_self`).

## This module

Helpers are in the namespace `Langlands.AbelianVariety.FrobeniusWeil`.

### Weil numbers

- `isWeilQNumber_of_normSq`: let `π` be integral over `ℤ`, and suppose every complex root of
  `minpoly ℚ π` has `|z|² = q`. Then every such root is a `q`-Weil number. The root `z` is
  a root of the monic integer polynomial killing `π`, so it is an algebraic integer. Its
  conjugates are roots of `minpoly ℚ z`, which divides `minpoly ℚ π`. The characterization
  `isWeilNumber_iff` of the `WeilConjectures` package then applies.
- `isIntegral_int_map`, `isIntegral_rat_of_int`, `isIntegral_int_iff`: integrality over `ℤ`
  is preserved by ring homomorphisms and implies integrality over `ℚ`. It does not depend on
  the choice of `ℤ`-algebra structure. The endomorphism rings here get a `ℤ`-algebra
  structure from their linear category. It is mathematically the default one but not
  definitionally equal to it.

### From abelian varieties to abelian schemes

`End⁰(A)` is `ℚ ⊗[ℤ] End(commGroupScheme A)`, while the abelian scheme
`toAbelianScheme A` has the rational endomorphism algebra `AbelianScheme.End0` of the
rationalized category.

- `endToAbelianScheme`, `endHomEquiv`: the endomorphism ring of the group scheme is that of
  the abelian scheme. `intAlgHomOfRingHom` regards a ring homomorphism as a `ℤ`-algebra
  homomorphism for any `ℤ`-algebra structures.
- `end0ToAbelianScheme : End0 A →ₐ[ℚ] AbelianScheme.End0 (toAbelianScheme A)`, with
  `end0ToAbelianScheme_apply` (it is `ℚ ⊗ endHomEquiv`), `end0ToAbelianScheme_injective`, and
  `end0ToAbelianScheme_frobenius0`: it sends `frobenius0 A` to the image of the Frobenius.
- `isIntegral_frobenius`: that image is integral over `ℤ`, since
  `toAbelianScheme A ⟶ toAbelianScheme A` is a finitely generated `ℤ`-module
  (`AbelianScheme.homFiniteFreeField`).

### Rosati data and positivity over a field

- `exists_prime_ne_zero`: in any field, `2` or `3` is a nonzero prime.
- `closureTraceLinear`: the `ℓ`-adic trace `RosatiTrace.closureTrace` as a `ℚ`-linear map.

### The relation `π^† = q π⁻¹`

Let `b : Spec K ⟶ Spec k` be any field extension.

- `frobeniusBaseChange A b`: the base change of the Frobenius to the abelian scheme
  `(baseChange b).obj (toAbelianScheme A)` over `K`.
- `classOf_pullback_frobenius`: the Frobenius `π` of `A` satisfies `[π^* L] = q [L]` for
  every line bundle `L`. Its scheme map is the absolute Frobenius
  `iterateFrobenius (log_p q)`, so this is `FrobeniusLineBundle` with
  `p^{log_p q} = q` (`FiniteField.ringChar_pow_log_card`) and
  `MumfordPicardClass.classOf_powLineBundle`.
- `classOf_pullback_frobeniusBaseChange`: the same holds for the base-changed Frobenius
  and every bundle `L_K` pulled back from `A`. The base-changed Frobenius followed by the
  projection is the projection followed by `π`
  (`PolarizedEtaleDescent.hom_baseChangeMap_fst`), and pullback of Picard classes is
  functorial (`Group.pullback_comp`) and additive.
- `rationalBaseChangeEnd_frobenius0`, `isIntegral_frobeniusBaseChange`: rational base
  change sends the image of `frobenius0 A` to the base-changed Frobenius, which is
  integral over `ℤ`.
- `involution_frobeniusBaseChange` (**`π^† = q π⁻¹`**): let `λ` be the Mumford homomorphism of
  Mumford data `d` over `K` whose line bundle is pulled back from `A`, and suppose `λ` is
  rationally invertible. Then the Rosati involution of `λ` satisfies `π^† π = q`, `π` is a
  unit, and `π^† = q π⁻¹`, for the base-changed Frobenius `π`. This is
  `MumfordPullbackRelation` applied with `n = q`.

### The theorem

`abelianVarietyFrobeniusWeil`: let `K = AlgebraicClosure k` and `A_K` the base change of
`toAbelianScheme A`.

1. The composite `e₀` of `end0ToAbelianScheme A` and `rationalBaseChangeEnd b` is an
   injective `ℚ`-algebra map. Injectivity of the second map is
   `rationalBaseChangeIsFaithful_field`. It sends `frobenius0 A` to the base-changed
   Frobenius `π`, so both have the same minimal polynomial (`minpoly.algHom_eq`).
2. `π` is integral over `ℤ`, so by `isWeilQNumber_of_normSq` it remains to show `|w|² = q`
   for every complex root `w` of `minpoly ℚ π`.
3. Take Mumford data `d₀` of an ample line bundle `L` on `A` over `k`
   (`SurjectiveHomQuasiSection.nonempty_mumfordData`). Its pullback `L_K` to `A_K` is ample
   (`fieldBaseChangeAmple`). Let `d` be the Mumford data of `L_K`, `W = dualData A_K`, and
   `λ = d.hom W`. The additivity of the dual map is `fieldDualSchemeMapAdditivity`. `λ` is
   an isogeny (`MumfordData.isIsogeny`), hence rationally invertible
   (`IsIsogeny.isIso_rationalization_of_localRing`).
4. `involution_frobeniusBaseChange` gives `π^† π = q`. Pick a prime `ℓ` invertible in `K`.
   Positivity (`RosatiTrace.trace_involution_mul_self_pos`) makes `a ↦ tr_ℓ(a^† a)` a
   positive rational function on `End⁰(A_K) ∖ {0}`. The Rosati involution reverses
   products (`Rosati.involution_mul`). `PositiveFormSimilitude.normSq_eq_of_involution_mul_self`
   then gives `|w|² = q`.
