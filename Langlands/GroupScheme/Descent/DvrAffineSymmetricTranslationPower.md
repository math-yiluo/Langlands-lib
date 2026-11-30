# Symmetric translation powers for affine parameter opens over a strictly Henselian DVR

## Statement

`SymmetricTranslationFamily.exists_symmetricTranslationPower_of_affineParameter`
works over a strictly Henselian discrete valuation ring `R`, that is, a
Henselian DVR with separably closed residue field. Let `G` be a group
scheme over `Spec R` that is smooth, separated and quasi-compact. Let `A`
be an affine scheme over `Spec R` that is smooth with geometrically
integral fibres, and let `i : A → G` be a morphism over `Spec R`. Let `e`
and `a` be sections of `A` over `Spec R` such that `i ∘ e` is the unit
section of `G`. Let `L` be any line bundle on `G`, and let `t` be right
translation by the section `i ∘ a`. Then there is an integer `n > 0` with
an isomorphism

`(t^* L)^{⊗ n} ⊗ ((t⁻¹)^* L)^{⊗ n} ≅ L^{⊗ (n + n)}`.

## Proof

Let `c` be the class `t^* L ⊗ (t⁻¹)^* L ⊗ L^{⊗ -2}` in the group of
line-bundle classes of `G`. The scheme `G` is Noetherian and its stalks
are domains. Hence its irreducible components give finitely many
disjoint open integral components, which cover `G`.

On each component the restriction of `c` is the value at `a` of the
symmetric translation family class of `SymmetricTranslationFamily`. If
the component meets the closed fibre, strict Hensel lifting gives a
section of the component over `Spec R`. The pointed DVR comparison
`exists_pow_atSection_eq_one_over_dvr` of
`DvrSymmetricTranslationOnComponent` then shows that this value is
torsion. Otherwise the component lies over the generic point, so its
structure morphism factors through the spectrum of the fraction field.
There the field comparison `exists_pow_pullback_eq_one_of_field` of
`FieldSymmetricTranslationFibre` shows directly that the value is
torsion.

`LineBundle.exists_pow_eq_one_of_disjoint_openCover` combines the
componentwise exponents into one positive exponent `n` with `c^n = 1`.
The resulting equality of classes gives an isomorphism of actual tensor
powers. Distributivity of tensor powers over tensor products, and the
addition rule for tensor powers, rewrite it in the stated form.

This is the symmetric specialization of Bosch, Lütkebohmert and
Raynaud, *Néron Models* (1990), §6.3, Theorem 1 and Lemma 2, and
§6.4, Proposition 2, printed pp. 149–151 and 153–154.
