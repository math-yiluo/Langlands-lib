# The external product of level Hecke algebras

For subgroups `K ⊆ G` and `L ⊆ H` and a commutative coefficient ring `R`, `productTensorHom`
sends the tensor product of the two level Hecke algebras to the Hecke algebra of `K × L`.
It sends a pure tensor of functions to their external product on pairs of left cosets.

The construction uses the coset convolution in [`LevelHeckeAlgebra`](../../Shimura/LevelHeckeAlgebra.md).
The coset equivalence intertwines left translation with coordinatewise translation, so the
product of two invariant functions is invariant under the product level. The sum defining the
Hecke action splits into an iterated sum over the two coset spaces. Applying this identity to
the permutation representation and using bilinearity gives multiplicativity. The tensor of
the two delta functions at the identity cosets is the delta function at the product identity.

The action formula identifies the action of a pure Hecke tensor on a pure tensor of fixed
vectors with the tensor of the two individual actions. For compact open levels, the external
product of two double-coset indicators is the indicator of the product double coset.
`productTensorHomOfEquiv` transports the algebra map along a group equivalence carrying a
subgroup to the product level, using [`LevelHeckeTransport`](LevelHeckeTransport.md).
The pure-tensor evaluation and action formulas also hold for this transported map.
