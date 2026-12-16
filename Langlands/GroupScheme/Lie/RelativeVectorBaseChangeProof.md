# Equivariant base change of the relative Lie scheme

`Langlands.GroupScheme.Lie.relativeVectorBaseChange` proves all four parts of
`RelativeVectorBaseChangeStatement` in every universe. The starting datum is
an arbitrary `RelativeVector G` over a scheme `S`. The proof uses its natural
bijections with the identity kernel on the split thickening and its formula
for conjugation. It requires no further hypotheses on the group or the base.

## Group isomorphisms

The identity of `V.X` corresponds to a universal kernel point on the
thickening of `V.X`. Postcompose this point with a group morphism `i` and
use the inverse point bijection of `W` to obtain a map `V.X ⟶ W.X`.
Naturality gives the postcomposition formula on every test scheme.
For an isomorphism the construction with the inverse gives the inverse map.
Evaluating the formula at the identity of `V.X` also gives uniqueness.
Postcomposition preserves products and inverses, so it carries conjugation
by the lifted acting point to conjugation by its image. This proves the
specified equivariance.

## Pulling back a model

For `b : U ⟶ S`, write `b₀ T` for `(Over.map b).obj T`. The split thickening
uses the absolute product with `dualSpec`. Thus `b₀ (T[ε])` and `(b₀ T)[ε]`
differ only in the placement of parentheses in their structure maps.
Composing `GroupScheme.baseChangePointsEquiv` on the thickening with this
identification gives a multiplicative equivalence `thickPoints` from
`(b*G)(T[ε])` to `G((b₀ T)[ε])`. Its underlying map on points is composition
with the first projection. It commutes with restriction to the zero section
and with lifting group elements along the projection of the thickening.

Take `b* V.X` as representative. Its structure morphism is affine by base
change. To obtain the point bijection, transpose a point by the map-pullback
adjunction, apply `V.points` on `b₀ T`, and use the inverse of `thickPoints`
restricted to the identity kernels. Naturality follows after projection,
since both restrictions use the product of the same test morphism with the
identity of `dualSpec`.

The model carries `pullAction b V.adjointAction` itself. For any scheme
action, `pullAction_apply` shows that transposing the result of the pulled-back
action gives the original action on the transposed arguments. This follows
by naturality of the adjunction and by checking the monoidal comparison on
both product projections. Applying `thickPoints` now reduces the conjugation
formula to `V.adjoint_spec` by multiplicativity and compatibility with the
projection of the thickening.

For any other model `W` of `b*G`, the projection formula in
`IsRelativeVectorBaseChange` is equivalent to inducing the identity of
`b*G` on kernel points from `W` to the model just constructed. The group
isomorphism result therefore supplies the comparison, uniqueness and
`PullEquivariant`.

## Coherence

For the identity base change, `project_id` identifies composition with
`Over.pullbackId` with transposition followed by restriction along the
inverse of `Over.mapId`. On the thickening this restriction is the identity
on underlying schemes. The two comparisons agree on the universal kernel
point by `GroupScheme.baseChangeIdIso_hom_left`.

For successive base changes `b` and `c`, move the inverse of
`Over.pullbackComp c b` to the iterated side and transpose along `c ≫ b`.
By `project_comp` the iterated side transposes first along `c`, then along
`b`, with restriction along `Over.mapComp c b`. Again the latter induces
the identity on the underlying thickening. The two projection formulas give
two successive first projections on the kernel point of the iterated model.
By `GroupScheme.baseChangeCompIso_inv_fst` this equals applying the inverse
group comparison and then the direct projection. The inverse cancels the
group comparison prescribed on the universal point of the direct model.
Injectivity of the point bijection and the adjunction gives the required
equality of isomorphisms.
