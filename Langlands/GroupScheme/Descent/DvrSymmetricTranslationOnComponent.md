# Symmetric translation powers on a pointed integral DVR scheme

## Statement

`SymmetricTranslationFamily.exists_pow_atSection_eq_one_over_dvr` works
over a discrete valuation ring `R` with fraction field `K`. Let `G` be a
group scheme over `Spec R`. Let `X` be an integral scheme over `Spec R`
that is smooth, separated and quasi-compact, with a section `z`. Let `A`
be an affine scheme over `Spec R` that is smooth with geometrically
integral fibres. Let `v : X → G` and `i : A → G` be morphisms over
`Spec R`. Let `e` and `a` be sections of `A` such that `i ∘ e` is the unit
section, and let `L` be a line bundle on `G`. Write `c` for the family
class `familyClass G v i [L]` on `X ×_R A` of `SymmetricTranslationFamily`.
Then some positive power of the evaluation of `c` at `a` is trivial. That
evaluation is the class
`(t ∘ v)^* L ⊗ (t⁻¹ ∘ v)^* L ⊗ (v^* L)^{⊗ -2}` on `X`, where `t` is right
translation by `i ∘ a`.

## Proof

Let `P = X ×_R A`, with projections `q : P → X` and `r : P → A`. The
morphism `q` is smooth with geometrically integral fibres, so `P` is
integral. On the generic fibres over `Spec K`, the scheme `X_K` is a
nonempty open of `X`, hence integral. It is smooth with the section
induced by `z`, hence geometrically integral over `K`. So the
projection `r_K : P_K → A_K` is smooth with geometrically integral
fibres. The section `z` gives sections `y ↦ (z, y)` of `r` and of `r_K`.

Let `F` be the function field of the integral affine scheme `A_K`. The
field comparison `exists_pow_pullback_eq_one_of_field` of
`FieldSymmetricTranslationFibre`, applied over `F`, shows that some power
`c^n` becomes trivial on the fibre of `r_K` over the generic point of
`A_K`. The stalks of the smooth schemes over the DVR are factorial. The
first vertical comparison `eq_pullback_section_of_fractionField` of
`VerticalLineBundleClasses`, for `r_K` and its section, then shows that
`c^n` on `P_K` is pulled back from its restriction along the section.

That restriction is the generic fibre of the class `m = (z, ·)^* c^n`,
which is already defined on `A` over the DVR. So `c^n` and `r^* m` agree
on the generic fibre of `P`. The second vertical comparison
`equal_section_classes_of_fractionField_parameterClass`, for `q` with
the two sections `x ↦ (x, e)` and `x ↦ (x, a)`, shows that `c^n` has the
same evaluation at `e` and at `a`. The evaluation at `e` is trivial by
`pullback_atUnit`.

This implements the specialization of Bosch, Lütkebohmert and
Raynaud, *Néron Models* (1990), §6.3, Lemma 2, printed pp. 150–151,
to the comparison of symmetric translates.
