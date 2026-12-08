# Landing of the blockwise transfer in the refined induction

`slice_flatten_mem_leviProduct` applies the factorization of the inducing
character to a coarse slice in the span of products of inner induced
functions. On each product it replaces the inner functions by their slices
at the identity. Those inner slices belong to the respective inner Levi
products. Expanding their finite linear combinations and reindexing the
resulting products gives the required flattened Levi product.

`LeviTensor.TransferData.transfer_mem_flattenedInduced` applies this result
to transfer from coarse sections to the inner induced functions. The
transfer commutes with right differentiation and its coarse slices belong
to the product span of the smooth inner induced spaces. The flattened
radical factors into outer and inner unipotents. Outer invariance follows
from the transfer and inner invariance follows from the covariance of the
coarse slices, since the inducing character is trivial on the inner
unipotents. These arguments apply also to all iterated derivatives of the
transfer. Its smoothness and compact finiteness follow from the general
transfer lemmas.

This is the landing direction of the induction in stages used in
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.11, p. 641.
