# The relative Lie scheme and its canonical affine charts

`Langlands.GroupScheme.Lie.relativeVector` proves `RelativeVectorStatement`
for every group scheme `G` affine over an arbitrary scheme `S`. It combines
`relativeVectorGluing`, `relativeVectorAffine` and `relativeVectorBaseChange`.

On each member of the affine open cover of `S`, the pulled-back group is
again affine, since its structure map is the second projection of the
pullback. The affine theorem gives a relative Lie scheme on each member.
Gluing supplies a global affine representative of the identity kernel with
its conjugation action.

Now fix any such representative `V` and any morphism `b` from `Spec R` to
`S`. Write `H` for the pulled-back group. The base change theorem gives a
model `W` for `H` and an isomorphism `d` from `W.X` to the pullback of `V.X`.
The affine theorem supplies an isomorphism `c` from `vectorScheme H` to
`W.X`. For every `R`-algebra `A`, the point formula for `d` projects the
kernel map to `G` after the pullback adjunction. Precomposition with
`affineThickeningMap A` then recovers the original dual-number point followed
by projection to `G`, by the formula for `c`. This proves the chart condition
for the composite. The action equations for `c` and `d` compose on every
scheme test, for every action representing the adjoint action on the affine
model.

For uniqueness, take `A = functionAlgebra H`. Surjectivity of `vectorPoints`
gives a kernel point corresponding to the identity of `vectorScheme H`.
The projection equations for two charts at this one point have the same
right side. Cancel the isomorphism `affineThickeningMap A` to obtain equal
underlying kernel maps. These determine the same kernel point, hence the
same point of `V.X` by the bijection `V.points`. The pullback adjunction
then gives equality of the chart morphisms. Since the calculation of the
projection holds for any `W`, `c` and `d` satisfying the two comparison
conditions, uniqueness also gives the stated compatibility with every such
factorization.
