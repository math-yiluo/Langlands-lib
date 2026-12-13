# Finite products in rational Lie coordinates

`IsSpecialUnitaryBasisFiniteProduct` specifies Haar measure on a finite adelic kernel. It requires local kernel Haar measures with `IsLocalSpecialUnitaryBasisHaar` for one rational Lie basis, and the cylinder formula `IsTamagawaFiniteProduct` for these measures with factors and residue all one. The base levels are the intersections of the local kernels with the order subgroups at level one.

For an involution of the second kind and a hermitian twist, fix a stable order and trace cylinders with matching local kernel order masses off the exceptional set. `FiniteTwistTraceCylinders.exists_basisFiniteProduct` realizes both full trace measures as adelic products with finite inputs satisfying the above condition. The two rational Lie bases may be chosen independently.

The proof uses the positive finite product of exceptional order masses to obtain Haar measure, then applies the common positive `kernelProductScale`. Applying `IsTamagawaFiniteProduct.smul_inv_rationalGramFactor` to the resulting finite trace product divides out every local Gram factor. The measure now satisfies the basis condition by `isLocalSpecialUnitaryBasisHaar_smul`. The accompanying real Gram factor on the finite measure cancels against the normalization of real basis Haar by the product identities of `SimilitudeFullTraceBasis`.
