# The Weyl group of the compact Cartan in the identity component

Let `B` be an elliptic Cartan of `⁰G` and `H` the identity component of `⁰G`. The compact Cartan of the real reductive structure on `⁰G` is `B ∩ H`. Every element of `B` is a product of an element central in `⁰G` and an element of `B ∩ H`, by `exists_center_mul_of_mem_ellipticCartan`. Conjugation fixes the central factors, so the two Cartans have the same normalizer and centralizer in `⁰G`. The centralizer is `B` by `mem_cartanSubgroup_iff_mem_centralizer`.

`compactCartanWeylGroupEquivIdentityComponent` identifies the compact Weyl group with `cartanIdentityComponentWeylSubgroup`. The proof projects elements of the compact Cartan normalizer to their ambient Weyl classes. This map is onto the classes represented in `H`, and its kernel is the centralizer of the compact Cartan in the compact Cartan normalizer. Taking the quotient gives the isomorphism with the indicated map on representatives.
