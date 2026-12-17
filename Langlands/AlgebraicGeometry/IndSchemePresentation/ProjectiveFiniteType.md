# Projective presentations are of finite type

Module `Langlands.AlgebraicGeometry.IndSchemePresentation.ProjectiveFiniteType`.

## Result

Let `k` be a commutative ring, `F` a functor on commutative `k`-algebras and
`P : IndSchemePresentation F` a presentation. The theorem
`Langlands.IndSchemePresentation.Projective.finiteType` deduces `P.FiniteType`
from `P.Projective` without changing the stages or transition maps.

## Proof

For each `n`, the hypothesis gives `IsProjectiveMorphism (P.X n).hom`.
The forward implication of
`AlgebraicGeometry.isProjectiveMorphism_iff_isHQuasiProjective_and_isProper` in
`StacksFrontier.AlgebraicGeometry.QuasiProjective.HProjective` gives properness
as its second conjunct. From this Lean infers that the structure morphism is
locally of finite type and quasi-compact. These are the two conditions in
`P.FiniteType` at `n`.

## Use

When `k` is a field, `Langlands.GroupScheme.Loop.glGrassmannianProjective`
gives a projective presentation of the affine Grassmannian of `GL_r` over
`k[[t]]`. Applying `Projective.finiteType` supplies the finite type hypothesis of
`Langlands.IndSchemePresentation.immersionSubfunctorStatement`, which pulls
the presentation back along an immersion on affine tests.
