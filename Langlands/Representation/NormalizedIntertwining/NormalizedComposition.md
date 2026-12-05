# Existence and composition of normalized presentations

Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.1, p. 607, define the
normalized operator as `r⁻¹ M` and state its cocycle identity in (1). Here the
existence theorems use `UnnormalizedPresentationExistence` and
`InversionPairFactorsExistence` as hypotheses. The composition theorems also use
`NormalizedCocycleStatement`.

Write `r = a/b` with regular functions from `PresentationCalculus`. Given a
presentation `P₀` of `M`, `normalizedScale` multiplies its numerator by `b` and its
denominator by `a`. To find a point where the new denominator is nonzero, use a
real parameter vector with coordinates proportional to `σ(i)`. A sufficiently
large positive multiplier puts every inversion difference in the half-plane of
regularity of `P₀`. It also makes the arguments of the pair L-polynomials in `a`
close to zero. Their constant coefficient is one, so each evaluation is nonzero.
The scaled presentation satisfies the defining identity of a normalized
presentation.

For regular presentations of the two factors at `s` and `σs`, the product of the
denominators is nonzero at `s`. This permits the use of `RationalFamily.compose`.
Compare this composite with the presentation `normalizedScale` of the product
permutation. The cocycle gives an identity after multiplication by the two
denominators. Substitution of the scaled numerator and denominator gives exactly
the identity required by `IsNormalizedPresentation` for the composite.

When a presentation of the product is already regular at `s`,
`value_eq_comp_of_normalized` divides the cocycle identity by the denominators at
that point. The resulting equality is the composition formula for the values.
