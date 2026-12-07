# Regrouping the rational unitary classes of an ambient class by Gram classes

## Setting

The setting is that of `HarrisClozelUnitaryGramClasses`. `E` is a totally real number field and `F` a totally complex quadratic extension of `E`. `A` is a central division algebra of finite dimension over `F` with an involution of the second kind `σ`, and `s = σ.involution`. For a unit `δ`, the twisted norm `a = (s).twistedNorm δ = δ s(δ)⁻¹` is regular over `F`. Its centralizer `C` is a field, quadratic over the fixed field `C₀ = regularNormFixedField σ δ`. `𝔸` denotes the adèles of `E`. `QuadraticIdeleNormClass C₀ C` is the group of idèles of `C₀` modulo norms of idèles of `C`. A Gram class is the class there of the Gram value `x s(x)` of a conjugating unit, as defined by `unitaryGramClass` in `HarrisClozelUnitaryGramClasses`. All results assume `ha : a ∈ (s).unitary`.

## Rational Gram classes

- `IsAmbientUnitaryConjugate σ δ g` says that `g` is unitary and `g = y⁻¹ a y` for some unit `y` of `A`. Equivalently, `g` is a rational unitary element in the conjugacy class of `a` under `Aˣ`.
- `rationalGramClass ha g hg` is the adelic Gram class `unitaryGramClass` of `1 ⊗ y`, for a unit `y` with `y⁻¹ a y = g` chosen by `hg`. `rationalGramClass_eq` shows that every such `y` gives the same class. The two adelic conjugates `(1 ⊗ y)⁻¹ (1 ⊗ a) (1 ⊗ y)` both equal `1 ⊗ g`, so `unitaryGramClass_eq_iff` applies.
- `rationalGramClass_eq_iff`: two rational unitary conjugates `g` and `g'` of `a` are conjugate by a unitary unit of `A` exactly when their rational Gram classes agree. This is `isUnitaryConjugate_iff_unitaryGramClass_eq`, which rests on the Hasse norm theorem for `C / C₀`.
- `exists_rationalGramClass_eq`: if `C₀` has a real place, every adelic Gram class `unitaryGramClass ha x hx` is the rational Gram class of some rational unitary conjugate of `a`. This is `exists_rational_unitaryGramClass_eq`.

If `C₀` has a real place, these give a bijection between two sets: the rational unitary conjugacy classes in the ambient class of `a`, and the adelic Gram classes of the adelic unitary conjugates `x⁻¹ (1 ⊗ a) x` with `x ∈ (𝔸 ⊗_E A)ˣ`.

## Families of representatives

Let `g : Fin m → Aˣ` be a family of rational unitary elements. Consider the members in the ambient class of `a`, the subtype `{j // IsAmbientUnitaryConjugate σ δ (g j)}`, and their rational Gram classes.

- `injective_rationalGramClass`: if the `g j` are pairwise not conjugate under the unitary group of `A`, these Gram classes are pairwise distinct.
- `range_rationalGramClass`: let `P` be a condition on the units of `𝔸 ⊗_E A` that is invariant under conjugation by adelic unitary units. Assume three things: every `1 ⊗ g j` satisfies `P`; every rational unitary `g'` with `1 ⊗ g'` satisfying `P` is unitary-conjugate to some `g j`; and `C₀` has a real place. Then the Gram classes of the members in the ambient class of `a` are exactly the Gram classes `unitaryGramClass ha x hx` of the adelic unitary conjugates `x⁻¹ (1 ⊗ a) x` that satisfy `P`. For the reverse inclusion, `exists_rationalGramClass_eq` gives a rational `g'` with the same class. `unitaryGramClass_eq_iff` makes `1 ⊗ g'` adelically unitary-conjugate to `x⁻¹ (1 ⊗ a) x`, so `1 ⊗ g'` satisfies `P`. The covering hypothesis then gives `g j` unitary-conjugate to `g'`. If `g' = y⁻¹ a y` and `g j = c⁻¹ g' c`, then `g j = (y c)⁻¹ a (y c)` is again in the ambient class.

The family hypotheses are those of the representatives of a trace formula expansion: the classes in `ContributingTwistedClasses` are distinct, contribute, and cover all contributing rational classes. In that application, `P` is the condition that the test function does not vanish on the adelic conjugacy class.

## Origin

Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*, Publications mathématiques de l'IHÉS 73 (1991), §4.2, (4.4)–(4.5), printed p. 122, regroups the regular elliptic terms of the trace formula of the unitary group into stable orbital integrals. This module treats the rational unitary classes inside one conjugacy class of `Aˣ`. It states their correspondence with the adelic unitary classes as a reindexing of a family of class representatives by Gram classes. It does not formalize the identification of stable conjugacy with conjugacy under `Aˣ`. It contains no measures, volumes or orbital integrals.
