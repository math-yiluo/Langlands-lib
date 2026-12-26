# Finiteness by transport to a fixed split torus

`properFiniteness` proves `ProperFinitenessStatement` for the geometric
indices of the proper sum of Mœglin–Waldspurger X.5.1, pp. 1204–1205.
The two conjuncts are the private lemmas `ProperFamily.finite_indices`
and `ProperFamily.finite_regular`.

## Finiteness of the family

Let `principal` be the diagonal embedding of `rationalPoints G` into the
adelic points. For a member `l`, `diagonal_levi` identifies the image under
`principal` of the rational points of the range of the Levi embedding
`(R.P l).l ≫ (R.P l).p` with the rational Levi image `(R.levi l).MF`, by
naturality of the diagonal embedding.

If the family is nonempty, fix the maximal split torus $T$ of one member.
In `transported_index`, for each member `maximalSplitTorusConjugacy`
carries its maximal split torus to $T$ by a rational point $g$. The root
presentation writes its Levi as a cocharacter centralizer. Composing the
cocharacter with the torus isomorphism gives a `SemistandardSpectralIndex`
at $T$. By `Dynamic.centralizer_eq_comap_of_iso` the old Levi is the
inverse image of the new centralizer under conjugation by $g$. Evaluating
at the base and applying `diagonal_levi` gives conjugation by the inverse
diagonal image of $g$ from the new rational Levi to the old.

Choose one such index for each member. In `same_class`, equal indices
give rationally conjugate Levi images by composing the two conjugations,
and the uniqueness part of `ProperFamily.covers` then gives equality of
the family members. The resulting injection into the semistandard indices
at $T$, which are finite by `semistandardSpectralFiniteness`, proves
finiteness. An empty family is finite directly.

## Finiteness of the regular classes

This part assumes `LeviWeylCountStatement`. For any member the ambient
relative Weyl order is positive, since it is the `Nat.card` of a finite
nonempty group. The product identity in `LeviWeylCountStatement` then
forces the rational normalizer quotient `WeylGroup Γ (R.levi l).MF` to
have nonzero `Nat.card`, so it is finite. For a nonempty set of twisted
classes, choosing a class identifies the set with that quotient by
`torsorEquiv`. In the empty case finiteness is immediate. Passing to the
subtype of regular classes finishes the proof.
