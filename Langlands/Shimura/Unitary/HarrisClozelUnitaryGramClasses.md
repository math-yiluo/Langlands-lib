# Gram classes of the unitary conjugates of a regular unitary element

## Setting

`E` is a totally real number field, `F` a totally complex quadratic extension of `E`, and `A` a central division algebra of finite dimension over `F`. `σ : SecondKindInvolution E F A` is an involution of the second kind; write `s = σ.involution`, an involution of the `E`-algebra `A`. For a unit `δ` of `A`, `a = (s).twistedNorm δ = δ s(δ)⁻¹` is its twisted norm, assumed regular over `F` (the instance `hreg`). Then the centralizer `C = (s).normCentralizer δ` of `a` in `A` is a field. The involution twisted by `δ`, `c ↦ δ s(c) δ⁻¹`, restricts to `C`. Its fixed field is `C₀ = regularNormFixedField σ δ`, and `C / C₀` is a quadratic extension of number fields. `i₀ = regularNormFixedUnitsVal σ δ : C₀ˣ →* Aˣ` is the inclusion of units. The Gram value of a unit `y` is `(s).leftGram y = y s(y)`.

Except for `leftGram_baseChangeUnit` and `baseChangeUnit_mem_unitary`, which hold for all units, every result below assumes that `a` is unitary (`ha : a ∈ (s).unitary`, that is, `a s(a) = 1`). Then the twisted involution on `C` is the restriction of `s`. A unit `y` gives a unitary conjugate `y⁻¹ a y` exactly when `y s(y)` commutes with `a` (`conj_mem_unitary_iff_leftGram_commute`). Two such conjugates are conjugate by a unitary unit exactly when `y' s(y') = c (y s(y)) s(c)` for a unit `c` commuting with `a` (`unitaryConjugate_iff_leftGram_congr`, in `UnitaryOrdinaryConjugacy`).

## Rational Gram parameters

- `regularNormFixedUnitsVal_norm_eq_leftGram`: for `x ∈ Cˣ`, the quadratic norm `N_{C/C₀}(x)`, read in `A`, is the Gram value `x s(x)`. The quadratic norm is the product of `x` and its conjugate (`regularNorm_fieldNorm`), and the conjugation on `C` is `s` because `a` is unitary.
- `exists_regularNormFixedUnitsVal_eq_leftGram`: if `y⁻¹ a y` is unitary, then `y s(y)` lies in `C₀`. It commutes with `a`, so it lies in `C`, and it is fixed by `s`.
- `isUnitaryConjugate_iff_div_mem_norm`: let `y⁻¹ a y` and `y'⁻¹ a y'` be unitary, with Gram values `i₀ l` and `i₀ l'`. They are conjugate by a unitary unit of `A` exactly when `l' / l` is a norm of a unit of `C`. Here `C` is commutative, so the congruence `y' s(y') = c (y s(y)) s(c)` reads `l' = l N_{C/C₀}(c)`.

## After extension of scalars

Let `R` be a commutative `E`-algebra and `sR = (s).baseChange R`. The extended twisted norm is `1 ⊗ a` (`twistedNorm_baseChange`). The centralizer of `1 ⊗ a` in `R ⊗_E A` is `C ⊗_{C₀} (C₀ ⊗_E R)`, embedded by `regularNormTensorUnitsVal`; its `s`-fixed part is `C₀ ⊗_E R`, embedded by `regularNormBaseChangeFixedUnitsVal`, and the norm of the quadratic tensor algebra is `tensorNormUnits` (all in `HarrisClozelRegularNormBaseChange`).

- `exists_regularNormBaseChangeFixedUnitsVal_eq_leftGram`: if `x⁻¹ (1 ⊗ a) x` is unitary for a unit `x` of `R ⊗_E A`, then the Gram value `x sR(x)` is a unit `k` of `C₀ ⊗_E R`.
- `isUnitaryConjugate_baseChange_iff_div_mem_norm`: with Gram values `k` and `k'` of `x` and `x'`, the elements `x⁻¹ (1 ⊗ a) x` and `x'⁻¹ (1 ⊗ a) x'` are conjugate by a unitary unit of `R ⊗_E A` exactly when `k' / k` is a norm from `C ⊗_{C₀} (C₀ ⊗_E R)`. The proof follows the rational one. It uses the Library facts that the norm of a centralizer unit `z` is `z sR(z)` (`regularNormBaseChangeFixedUnitsVal_norm_of_unitary`) and that centralizer units commute with fixed units.
- `leftGram_baseChangeUnit` and `baseChangeUnit_mem_unitary`: `1 ⊗ y` has Gram value `1 ⊗ y s(y)`, and `1 ⊗ g` is unitary when `g` is.

## Adelic Gram classes

Take `R = 𝔸_E`, the adèles of `E`. The units of `C₀ ⊗_E 𝔸_E` are the idèles of `C₀` (`regularNormFixedIdeles`). Under this identification the tensor norm becomes the idèle norm from `C` (`regularNormFixedIdeles_norm`, in `HarrisClozelAdelicNormObstruction`). `QuadraticIdeleNormClass C₀ C` is the quotient of the idèles of `C₀` by the norms of idèles of `C`. This quotient is not taken modulo principal idèles.

- `unitaryGramClass ha x hx`: for an adelic unit `x` with `x⁻¹ (1 ⊗ a) x` unitary, the class of the idèle of the Gram value of `x`. The Gram value is unique, because the embedding of fixed units is injective. `unitaryGramClass_eq` computes the class from any Gram parameter.
- `unitaryGramClass_eq_iff`: two adelic unitary conjugates `x⁻¹ (1 ⊗ a) x` and `x'⁻¹ (1 ⊗ a) x'` are conjugate by an adelic unitary unit exactly when their Gram classes agree.
- `unitaryGramClass_baseChangeUnit`: for a unit `y` of `A` with Gram value `i₀ l`, the Gram class of `1 ⊗ y` is the class of the principal idèle of `l`.
- `isUnitaryConjugate_iff_unitaryGramClass_eq`: two rational unitary conjugates `y⁻¹ a y` and `y'⁻¹ a y'` are conjugate by a unitary unit of `A` exactly when the adelic Gram classes of `1 ⊗ y` and `1 ⊗ y'` agree. Both conditions reduce to the principal idèle of `l' / l` being an idèle norm. By the Hasse norm theorem for the cyclic extension `C / C₀` (`principalIdele_mem_quadraticNorm_range_iff`), that holds exactly when `l' / l` is a norm from `C`.
- `exists_rational_unitaryGramClass_eq`: if `C₀` has a real place, every adelic Gram class `unitaryGramClass ha x hx` is the Gram class of `1 ⊗ y` for a rational unitary conjugate `y⁻¹ a y`. This is `exists_rational_unitaryConjugate_of_regularNorm` (in `HarrisClozelRegularGramObstruction`) combined with `unitaryGramClass_eq_iff`.

## Origin

Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*, Publications mathématiques de l'IHÉS 73 (1991), §4.2, (4.4)–(4.5), printed p. 122, writes the stable orbital integral `SO_γ(f)` at a regular elliptic `γ` of the unitary group as the sum of the orbital integrals `O_δ(f)`. The sum runs over the `δ` in the adelic unitary group that are stably conjugate to `γ` at every place, modulo conjugacy in the adelic unitary group. For a regular element with centralizer field `C`, these classes are classified by norm classes of the quadratic extension `C / C₀`: two of them are conjugate exactly when their norm classes agree. Not every norm class occurs. For instance, at a real place of `E` where the unitary group is compact, Gram values are positive at every real place of `C₀` above it, and so are norms from `C`.

The adelic points of the unitary group are the unitary units of `𝔸_E ⊗_E A` for the scalar extension of `s`. In these coordinates, this module proves the classification for the conjugates of `a` by units of `A` and of `𝔸_E ⊗_E A` (`unitaryGramClass_eq_iff`), together with the comparison of rational and adelic conjugacy (`isUnitaryConjugate_iff_unitaryGramClass_eq`). It does not determine which norm classes occur. The module contains no measures and no orbital integrals.
