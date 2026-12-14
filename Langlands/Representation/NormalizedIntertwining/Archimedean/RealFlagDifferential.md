# Differentiating block determinants in a paired basis

`realFlagDifferential` supplies the infinitesimal compatibility needed for a one-dimensional coefficient of the real flags in the translation argument of Mœglin–Waldspurger, §I.7. It is a matrix calculation derived from the Cartan involution and the determinant differential at the identity.

Let $B$ be the block shape, $\sigma$ the pairing involution, $c_a$ complex trace coefficients and $z_a$ integers. The hypothesis `RealFlagIntegral` says that $c_a-z_a$, pulled back to individual coordinates, is invariant under $\sigma$. For any compact tangent curve through the identity the derivative at zero of the product of the diagonal block determinants raised to powers $z_a$ equals `realFlagTrace` with coefficients $c_a$. The formula concerns the derivative at the identity even when the curve does not preserve the blocks.

The proof differentiates each matrix entry after the fixed change of basis using real linearity. On compact tangents the paired diagonal entries are negatives of each other by the Cartan involution, so the invariant remainder contributes zero to the trace. Each block starts at the identity. Its determinant has derivative the block trace, and the integer power rule and finite product rule give the sum of those traces with weights $z_a$.
