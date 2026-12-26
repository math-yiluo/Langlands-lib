# Transfer rows for bases realized in the ambient product

Arthur, *A stable trace formula I*, §5, pp. 75–79, uses tensor product
bases on the full product of local groups and subsets of these bases on
the height domain. `DistributionBasis.AmbientProducts` formalizes the
part of this convention used to transfer the products in *A stable trace
formula III*, §3, pp. 39–41. For each semisimple part there is a linear
map from its distribution space to functions of tuples of local tests.
It realizes each invariant basis vector as a product of members of the
linearly independent local families, and each extended basis vector as
a product of local linear combinations with given finite rows. The map
`loc` on invariant indices is injective. Its image need not contain all
tuples. Existence of these ambient realizations is an input.

For arbitrary local values $z_w(i)$, `contract` gives
$$
 \sum_\gamma \Delta(\delta,\gamma)\prod_w z_w(\gamma_w)
 =\prod_w\left(\sum_i \Delta_w(\delta_w,i)z_w(i)\right).
$$
The sums run over the supports of the corresponding rows. To prove the
identity, use local linear independence to take a linear left inverse of
the local linear combination map. Compose it with evaluation of the
resulting coefficients against $z_w$. The resulting `probe` has the
prescribed values on the ordinary local family. `productTransform`
combines these probes into a single functional on functions of tuples.
Apply this functional after the ambient map to the expansion of the
extended basis vector in its semisimple part. The two descriptions of the
ambient images give the two sides of the displayed identity.

`endoscopic` applies the expansion in `transferRows` to a test whose
invariant coordinates on the row support have the indicated product
values. Taking the $z_w$ to be point indicators instead gives `row_apply`.
The global row, extended by zero outside the image of `loc`, has value
$\prod_w\Delta_w(\delta_w,i_w)$ at every tuple $i$. In particular
`transfer_apply` computes its individual entries, and `support` identifies
the localized global support with the entire product of local supports.
