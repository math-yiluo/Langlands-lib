# Opposite Bruhat decomposition after reduction

`IntegralReduction.exists_reduction_upper_perm_lower` represents the reduction of each integral matrix as the reduction of a product $uwl$, with $u$ integral upper unipotent, $w$ a permutation matrix (`integralPerm`), and $l$ integral lower triangular. Only equality after reduction is asserted.

The field calculation `exists_upper_perm_lower` applies `BruhatNormalForm.exists_normalForm` to the product with the long Weyl element $W$. Moving $W$ back across the right upper unipotent matrix turns that factor into a lower unipotent matrix. Passing the diagonal part of the monomial matrix to the right of the resulting permutation simply reorders its entries. This yields the desired decomposition over the residue field. `IntegralReduction.lift` preserves zeros and ones, and hence the entry conditions on both triangular factors. The integral permutation reduces to the required permutation by the same property.
