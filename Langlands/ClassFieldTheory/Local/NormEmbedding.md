# Embeddings from reverse inclusion of local norm groups

Let $K$ be the carrier of a `PadicField` and let $L$ and $M$ be finite abelian extensions of $K$. If
$$
N_{M/K}(M^\times) \subseteq N_{L/K}(L^\times),
$$
`Langlands.ClassFieldTheory.Local.algHomOfNormSubgroupLE` constructs a $K$-algebra embedding $L \to M$. Here `LocalClassField.normSubgroup` is the image of the determinant norm on the multiplicative group. The extensions can be given separately and their carriers can lie in different universes.

The construction reduces to the intermediate-field correspondence in `NormExistenceOrder`. Choose embeddings of both fields in an algebraic closure of $K$. Their field ranges are finite abelian over $K$, and `normSubgroup_eq_of_baseAlgEquiv` transports the norm inclusion to these ranges. By `finiteAbelian_le_iff_normSubgroup_le`, the range of $L$ lies in the range of $M$. Compose the equivalence from $L$ to its range, this inclusion, and the inverse equivalence from the range of $M$ to $M$. The choice of embeddings need not be canonical.
