# Étale sections and vanishing on finite coproducts

The étale cohomology of a finite disjoint union is the product of the cohomology groups of the summands. Here `Etale.finiteCoproductCohomologyAssembly` gives this as bijectivity of the family of restriction maps on `Sheaf.H`. In degree zero the comparison with global sections intertwines pullback, so the family of pullbacks of sections is also bijective. For a morphism between two such coproducts that carries each summand into the corresponding summand, the inverse-image comparison for a square identifies its pullback of sections with the product of the summand maps. If those maps are isomorphisms, so is pullback of sections on the entire coproduct.

For vanishing, the comparison of `Sheaf.H` with cohomology defined by derived global sections identifies vanishing with the underlying group being a subsingleton. The restriction map injects into a product of subsingletons if all the summand groups vanish. The product over the empty set is a singleton, so the same proof includes the empty scheme.

These comparisons formalize the coproduct step in the finite-morphism calculation. [Stacks Project, proof of Proposition 59.55.2](https://stacks.math.columbia.edu/tag/03QP).
