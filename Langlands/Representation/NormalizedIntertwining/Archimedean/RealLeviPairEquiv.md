# The binary tensor model for real Levi coefficients

The reduction from (12) to (13) in Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, I.7, pp. 630–631, uses the two inducing factors separately. `RealLeviPairEquivStatement` describes the compact and infinitesimal actions after writing the compact-finite Levi product as a binary tensor of those factors. The two indices can be given in either order.

`realLeviPairEquiv` uses the inverse of `kFiniteTensorEquiv` and splits off the second slot in the indexed tensor. The remaining index set is a singleton, giving the first vector. `realLeviPairEquiv_actions` checks the three identities on product functions. Translation acts by the corresponding compact matrix in each block. A derivative replaces just one factor by its infinitesimal translate, so in the binary tensor it acts with the identity on the other factor. Tensor induction extends the identities to the entire Levi product.
