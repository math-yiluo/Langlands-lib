# Embedding into a product with decreasing segment weights

`InducingScalar.ordered_embedding` converts the multisegment classification of an irreducible representation \(Y\) into an embedding of any \(X\simeq Y^\vee\). The two genuine characters are inverse to each other. The ordering uses the scalar and positive twist factor of `KPInducingSegmentOrder`.

Choose the central character and the irreducible head presentation of \(Y\) from the classification. Apply `exists_order` to its multisegment. Equality of multisegments gives equality of weak labels, hence compatibility with the same central character. Both orders respect precedence, so the classification gives an isomorphism of the two products of heads. Transport the irreducible head to the new product.

The rank is positive, so this product has at least one factor. The segment contragredient formulas identify its smooth dual as another product of heads, with inverse central character, and give admissibility of the original product via `contragredient_of_pos`. Dualizing the head map and composing with the given isomorphism embeds \(X\) into that product. Its segment weights decrease by construction.
