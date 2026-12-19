# Comparing components through the fixed Weil functor

`Langlands.Ngo.Local.weilReduction` proves `WeilReductionStatement`.

Pass to the $K$-algebra $K\otimes_R B$. The branch becomes $c\otimes b\mapsto c p(b)$. Evaluation on $1\otimes b$ and tensor induction identify its stabilizer and transfer transitivity, as in the scalar extension calculation of `Langlands.GroupScheme.FixedWeil.RankProof`.

`FixedWeil.baseComparison` presents the affine points of the fibre of $G$ by the fixed Weil functor of this new algebra. To compare evaluation with the original convention, use the identity on $K$ from its restricted scalar structure to its given $R$-algebra structure. On $(c\otimes b)\otimes a$ tensor cancellation followed by evaluation gives $p(b)(ca)$, equal to $(c p(b))a$ by commutativity. Tensor induction and extensionality on characters give the equality of evaluations.

The first projection of a base-changed section is the composite of the base map with the original section. Using this formula and naturality of the given presentation identifies the character obtained by cancelling the scalar extension with the reduction of $q$. Finally `rationalFamilies` on the fibre and `weilFibreComponents` for the base-changed algebra give the same test by homomorphisms constant in integral affine families. Their equivalence proves the claim.
