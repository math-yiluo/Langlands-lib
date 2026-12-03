# Positive-depth points act trivially on the special-fibre Lie quotient

The module proves the infinitesimal half of the triviality statement in
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §13.3.4, pp. 470–471:
points of depth `t > 0` act trivially on `𝔤_{x,r}/𝔤_{x,r+}`. Here the statement is
proved for the algebraic representation of the special fibre of `𝒢_{x,0}` on the
quotient `moyPrasadSpecialFibreGradedQuotient` of the special-fibre Lie algebra at
depth `r` by the images of the strictly deeper tangent maps, and over every affine
test algebra of the residue field.

The argument follows the commutator estimate behind KP Proposition 13.2.5. The
integral commutator `𝒢_{x,t} × 𝒢_{x,r} ⟶ 𝒢_{x,t+r}` composed with the inclusion into
`𝒢_{x,r}` is `(g, v) ↦ (g v g⁻¹) v⁻¹`, and it sends `(g, 1)` to `1`. A generic lemma
evaluates its base change to the residue field at the constant dual-number point
`g` and at a tangent vector `X` of the depth-`r` special fibre. The value reduces to
the identity, so it is a tangent vector `Y` at depth `t + r`, and its image at depth
`r` is `Ad(g) X - X`. This is `moyPrasadSpecialFibre_differential_sub`. No lift of
the tangent vector to the integers is needed.

A second generic lemma shows that if `Ad(u) X - X` lies in the image of a tangent
map contained in the subspace killed by a split quotient projection, then the
matrix of `u` on the quotient is the identity. It uses the scalar extension of the
tangent matrix and of the projection, the intertwining property of the projection,
and the explicit section of the projection to see that the projection stays
surjective over the test algebra.
`moyPrasadSpecialFibreGradedQuotient_affineMatrix_eq_one` applies it to the image of
a depth-`t` point in the depth-zero special fibre, using
`moyPrasadSpecialFibre_range_le_deeperLie` for `t + r > r`.
