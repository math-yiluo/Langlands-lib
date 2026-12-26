# The group scheme on a representation of framed torsor classes

For an affine flat locally finitely presented commutative coefficient group
$J$, a family of parameters $a$ and a mark $x$, the following conditions
together are equivalent to the existence of a `RigidifiedRepresentation`
(`RigidifiedRepresentation.nonempty_iff`).

1. On every test over the parameter scheme, evaluation of sections of
   $J_a$ at the mark is injective.
2. A smooth scheme represents the presheaf of isomorphism classes of
   framed torsors, as a presheaf of sets.

`ofScheme` constructs the presentation from these data. In particular,
the second condition asks for no group structure on the scheme. This
separates the geometric representability issue in Ngô, *Le lemme
fondamental pour les algèbres de Lie* (2010), §4.5.6 and Proposition
4.5.7, pp. 62–63, from the group law and the rigidity of framed objects.

For the construction, identify the underlying presheaf of `rigidifiedGroups`
with the given presheaf and use the representing isomorphism to obtain
`classRepresentation`. The Yoneda construction `CommGrpObj.ofRepresentableBy`
gives `groupOfScheme` on the same scheme. The multiplication morphism
represents the product of the two projections. Pulling this product back
along a pair of points proves that the representing equivalence is
multiplicative (`representingEquiv`). The formula `rigidifiedClass_product`
then gives `value_product` for any contracted product of representatives.
Finally `ofEvaluation` uses injectivity to get uniqueness of framed arrows.
Conversely, a presentation includes thinness, which implies injectivity by
`rigidified_thin_iff`, and its underlying smooth scheme represents the classes.
