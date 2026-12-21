# Proof: constituents detected by the unadjusted alternating operator

This file proves `Langlands.Aubert.General.AlternatingConstituentExtractionStatement` as
`alternatingConstituentExtraction`, through one general lemma.

## `exists_irreducible_subquotient_of_linear_coefficient_ne_zero`

For any integer-linear map `L : FiniteLengthGrothendieckGroup ℂ G →ₗ[ℤ] ℤ` and a smooth
representation `A` of finite length with `L [A] ≠ 0`, there is an irreducible subquotient
`Z` of `A` with `L [Z] ≠ 0`.

Proof. Write `m = factorMap [A]` for the finitely supported function of composition
multiplicities and `b = realizeIrreducibles ℂ G` for the map sending an irreducible label to
its class. Since `realizeIrreducibles` is a left inverse of `factorMap`
(`realize_comp_factorMap`), `[A] = ∑_{c ∈ supp m} m(c) • b(generator c)`, so
`L [A] = ∑_c m(c) · L(b(generator c))`. A nonzero sum has a nonzero term
(`Finset.exists_ne_zero_of_sum_ne_zero`); write its label as the class of an irreducible
`Z` (`IrreducibleIsoClass.exists_eq`). Then `m(c) ≠ 0`, and since coefficients of an actual
finite-length object are nonnegative (`factorMap_coefficient_nonneg`) it is positive, so `Z`
is a subquotient of `A` (`factorMap_coefficient_pos_iff`). The other factor is
`L [Z] ≠ 0`, because `b(generator c) = [Z]`
(`realizeIrreducibles_generator_irreducibleIsoClass`).

## `alternatingConstituentExtraction`

Apply the lemma to `L = (coefficient of X) ∘ factorMap ∘ D_G`, where `D_G` is
`alternatingOperator P M U h hU hfl`. This gives an irreducible subquotient `Z` of `A` with
nonzero coefficient of `X` in `D_G[Z]`. By the class formula
`alternatingOperator_ofRepresentation`, this coefficient is
`∑_I (-1)^{|I|} · (coefficient of X in [i_I (r_I Z)])`, where `i_I (r_I Z)` has finite length
by `inductionJacquet_hasFiniteLength`. Some term is nonzero, so the coefficient of `X` in
`[i_I (r_I Z)]` is nonzero; it is nonnegative, hence positive, and `X` is a subquotient of
`(inductionJacquetFunctor (h I) (hU I)).obj Z` by `factorMap_coefficient_pos_iff`.
