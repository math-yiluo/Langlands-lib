# Evaluation of projected orbital sums

`HasOrbitalSum` records a representative family on a specified fibre that gives the prescribed sum for every compatible family of orbital measures satisfying a predicate on the ambient images of the centralizer measures. Existence of normalized measures is a separate condition.

`hasOrbitalSum_of_product` gives this property for a last factor when the original fibre is a product with one leading twisted class and each leading slice has the given value and measure normalization. Equivariance allows the two component actions to be recovered continuously by restriction and projection. The projected representatives and `OrbitalProductFibre.smul_sum_eq_project` then give the sum with a common scalar. For an empty original fibre and zero last test, `hasOrbitalSum_of_empty` needs only the existence of representatives on the last fibre. The original sum has no terms, and each orbit of the last test has identically zero integrand.
