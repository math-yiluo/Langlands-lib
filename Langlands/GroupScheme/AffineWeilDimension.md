# Dimension of an affine Weil restriction

The factor \([K:k]\) in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §3.11, pp. 54–55, arises from a dimension calculation for
Weil restriction. Let \(K/k\) be a finite separable field extension
and \(H/K\) an affine group of finite type of dimension \(r\).
`AffineWeil.dim_groupScheme` proves
\[
\dim\operatorname{Res}_{K/k}H=[K:k]r .
\]

For finite type algebras \(A,B\) over a field, take a finite injective
Noether normalization of \(B\). Tensoring with \(A\) preserves both
finiteness and injectivity. Equality of dimension under injective
integral maps reduces the tensor-product formula to the dimension of
a polynomial ring over the Noetherian ring \(A\). The zero algebra
case uses dimension \(\bot\).

Passing to global sections gives the sum formula for an affine fibre
product. `dim_pi` proves the dimension formula for a finite product
of affine groups of the same dimension, by induction using the empty
product and the decomposition of a product with one extra index.
`dim_baseChange` applies field extension invariance to the actual
global sections after pullback. Finally `embeddingProductIso` over
an algebraic closure gives one factor of dimension \(r\) per embedding
of \(K\), and separability gives the number of embeddings.
