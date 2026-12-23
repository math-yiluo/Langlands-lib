# Continuous matrix coordinates for the unitary GL twist

For a finite extension $E/F$ of nonarchimedean local fields with the
module topology on $E$, `PrincipalCuts.RestrictedGL.matrix` is the
continuous multiplicative equivalence
$$
 (\operatorname{Res}_{E/F}\mathrm{GL}_n)(F)\simeq\mathrm{GL}_n(E).
$$
Its underlying equivalence is `rationalMatrix` from `AubertUnitaryTwist`.
Both directions are continuous by composing three continuous comparisons.
The first identifies rational sections with affine points over $F$.
Here `rationalCoeffEquiv_eq` identifies the multiplicative bijection with
the map underlying `rationalPointsAffineHomeomorph`. The second is the
continuous base point equivalence of affine Weil restriction. The third
uses affine matrix coordinates for split GL over $E$.

Let $\sigma$ be an $F$-automorphism of $E$ with $\sigma^2=1$.
`matrix_twist` carries the action of `RestrictedGL.pinned` to `glTwist`
by the algebraic formula `rationalMatrix_twist`.

For `Y` a packet `GLComparison` over the specified $p$-adic field $E$,
`Y.Unitary σ hσ` says that its matrix automorphism agrees with this
`glTwist`. It implies involutivity by `glTwist_glTwist`. The predicate
allows any specified involution, in particular the nontrivial automorphism
of a quadratic extension. With $F$ of characteristic zero and the above
field hypotheses, `Y.unitaryCoordinates` builds `Y.Coordinates P` from
that agreement, a source for the restricted twist, and a compact set
with nonempty interior in its rational points. The equality of its
volume with the image volume at each of the two packet keys is assumed.
The same continuous matrix identification is used at both keys.
