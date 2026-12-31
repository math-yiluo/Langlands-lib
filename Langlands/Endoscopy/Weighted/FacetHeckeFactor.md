# Lifting the residual factorization

This is the group factorization in the proof of Waldspurger 2009, Proposition
4.5, pp. 1780–1781, with arbitrary residual witnesses as in `Transport.Indexes`.

`Chart.Lifts.conj_mem_alcoveFixer_iff` conjugates the full pointwise fixer
by a lift. The lift carries the points in the first alcove bijectively onto
those in the second using preservation of positions and of `SameAlcove`.
The equivalence follows by composing `Chart.Carries` in both directions.

`Inherited.At.factor_of_residual` assumes recognition of the two incident
alcove fixers by the two residual stabilizers. Lift `z₂, z', z₁` through the
surjective reduction map and call the product of the lifts `k`. The grade
maps of `m k⁻¹` agree with `σ` by the prescribed action identity. Its height
is unchanged and agrees with the height of a lift `g` of `n` by the flat
height calculation. Thus `factor_of_sends` places `m k⁻¹` in the right
coset of the second alcove fixer through `g`. The same argument places the
lift of `z'` in the right coset of the first alcove fixer through a lift
`g'` of `n'`, using `n' v = v` for the zero height. Absorbing the outer two
residual lifts gives `m = g i₂ g' i₁` with `i₂` and `i₁` in their respective
pointwise alcove fixers.
