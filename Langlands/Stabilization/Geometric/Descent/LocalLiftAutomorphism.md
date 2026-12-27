# Conjugation by local lifts on descendant points

Arthur, *A stable trace formula II*, §1, pp. 11–13, (1.4) and its derivation, involves the action of centralizer components on the unipotent terms. The normalization of orbital distributions in *A stable trace formula I*, §1, pp. 18–19, (1.4), motivates tracking this action on actual points before transporting measures. This module supplies the pointwise algebraic and topological arguments for the action.

`LocalDescendant.liftAut` transfers the automorphism of the kernel of the local component projection induced by conjugation by a lift along `pointsEquiv`. Under the inclusion of the descendant this is conjugation by that lift in the ambient product.

At each place the specified component map is a closed subgroup inclusion. Indeed, it represents the same subgroup functor as the canonical inverse image of the neutral centralizer, so they differ by an isomorphism of the source. This has two consequences.

* `liftAut_unipotent` maps a unipotent point into the ambient group and conjugates it there. `PolynomialPowers.of_map` then lifts polynomial powers through the closed immersion, which proves unipotence back in the descendant.
* `map_isClosedEmbedding` applies the closed embedding theorem on rational points of affine schemes. To prove `liftAut_continuous`, compose each coordinate with that embedding. Each composite is continuous by the inclusion formula and continuity of multiplication by fixed elements.

The automorphism acts on the full product of component points. Preservation of the height subgroup is not assumed.
