# Level operators with coefficients in a real algebra

The Bernstein realization needs the double coset action over the group algebra of the height flat. Its defining relations have real coefficients. This module transfers them from the complex convolution corner using the integral multiplication constants in `Langlands.Shimura.LevelHeckeBasis` and the comparison with the corner in `Langlands.Representation.Hecke.LevelHeckeCornerComparisonProof`.

The proof compares a product and a linear combination of two standard elements in each basis coordinate over $\mathbb C$. The product coordinate is the cast of a natural number. Injectivity of the real scalar map to $\mathbb C$ yields the equality over $\mathbb R$, which can then be mapped to any commutative real algebra. Equality of individual basis elements transfers by the corresponding double coset equality.

Under the corner equivalence hypothesized in `level_hom`, the images of the generators satisfy the unit, length additive and quadratic relations. Choosing a lift for each generator, transferring the relations and applying the presentation gives the algebra homomorphism. Equality for any other lift follows from the original corner formula.
