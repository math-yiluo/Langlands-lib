# Evaluating an absolute section after changing chambers

The normalization comparison in Mœglin–Waldspurger I.6.3 (13), p. 164, motivates comparing representatives computed in different chambers. This module derives a factorization for either projected absolute section.

`element` conjugates the common reflection into the positive system of the section. `flips` identifies its inverted indices by pulling them back through the chamber permutation and testing whether their projection is the distinguished index. It applies the inversion formula for the projected word to the inverse permutation.

`Normalized` requires the section to be trivial on elements preserving positivity and the conjugated reflection to fix the representative used to change chambers. For a change of embedding by an element fixed by the common reflection, `value_eq` writes the twisted conjugate of the chamber value as a homomorphic image of the absolute word. The homomorphism `carry` conjugates by the inverse of the chamber representative, applies the inverse chamber action, maps to the common group and conjugates by the change of embedding.

`Normalized.simple` and `Normalized.adjacent` apply the two disjoint factorization rules to this homomorphism. They require a covering of the projected indices by the specified orthogonal components and the images of the simple representatives under `carry`. Given commuting images of the component homomorphisms, this determines the transported word on the whole wall. `diagonal` computes the product homomorphism on tuples whose entries map into the coefficient torus, by moving its embedding across the finite product.
