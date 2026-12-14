# Both orders of exterior translation for real block induction

`RealExteriorTranslationOrdersStatement` treats the two orders in Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, I.7 (12), p. 630, before projection to the desired infinitesimal character. It assumes the two individual block embeddings and an injective intertwiner from the permuted induction to the original induction before translation. Both translated inductions then occur as Harish-Chandra subquotients of a single tensor module.

`realExteriorTranslationOrders` applies the two-block exterior translation theorem in each order. The sum of the two exterior degrees is permutation invariant. Tensoring the original intertwiner with the identity preserves injectivity over the complex numbers, so the inclusion presenting the permuted subquotient can be composed with this tensor map.

For an unchanged block, `realBlockTensorEmbedding_zero` supplies the embedding using exterior degree zero. All order-zero minors equal one, so the matrices on the degree-zero coefficient agree with the identity action. Their derivatives vanish. Tensoring with the constant vector of value one gives the embedding, with a left inverse from evaluation at the tuple of empty indices.
