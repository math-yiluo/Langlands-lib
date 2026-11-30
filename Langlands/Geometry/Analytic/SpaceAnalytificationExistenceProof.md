# Existence of analytifications of separated algebraic spaces

`spaceAnalytificationExistence` proves `SpaceAnalytificationExistenceStatement.{u}`.
For a complete ultrametric nontrivially normed field `K : Type u` and a
separated algebraic space `X` locally of finite type over `Spec K`, it gives
an object of `LocalizedCategory.{u, u, u}` and a point family satisfying
`IsAnalytification`.

The proof applies `spaceAnalytificationExistenceFiveInputReduction` to the
analytic chart quotient, the étale sheaf property for morphisms, source
descent of étaleness, preservation of étale maps by affine analytification,
and base change of analytic étale maps. The proofs of these five inputs
are, in order, `spaceAnalytificationChartQuotient`, `etaleHomSheaf`,
`localizedEtaleSourceDescent`, `affineAnalytificationLocalizedEtale` and
`localizedEtalePullbackBaseChange`.
The reduction also uses preservation of affine fibre products and of
joint surjectivity by affine analytification.

The reduction chooses a covering family of étale affine charts of `X` and
takes their analytic quotient. For each affine test point, its fibre
products with the charts are affine by separatedness. Their
analytifications cover the analytified test space by étale maps. The maps
from those pieces to the quotient agree on overlaps by the quotient
pullback squares and preservation of affine fibre products. The étale
Hom sheaf glues them into the map attached to the test point.

Uniqueness of this gluing gives naturality. For étale test points the
maps on the pieces are étale, so source descent gives étaleness of the glued
map. The point maps on the chosen chart family agree with the quotient
maps, which give joint surjectivity. For a fibre square of affine test
points, the reduction constructs lifts of arbitrary analytic cones
étale-locally using the chart comparisons. The Hom sheaf glues the unique
lifts, giving the analytic pullback.

The quotient construction follows the use of an analytic chart quotient
in Conrad–Temkin, *Non-archimedean analytification of algebraic spaces*
(2009), Definition 4.1.1 and the end of §4.1, printed pp. 18–19. Theorem
4.2.2 and its application at the end of §4.3, printed pp. 20 and 25, give
the separated existence result. The Lean conclusion is expressed through
the four fields of `IsAnalytification` in the localized category.
