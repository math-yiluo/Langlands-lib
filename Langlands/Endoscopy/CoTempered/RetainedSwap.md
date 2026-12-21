# Keeping the GL block after a tempered Jacquet step

In §§7.4–7.5 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
a smaller inducing parameter is obtained by interchanging the two special
linear factors of a tempered parameter. The GL factor of the original
maximal induction is kept. This module implements the parameter and Levi
part of that operation, given the tempered occurrence and a comparison of
residual ranks. It makes no assertion that the occurrence is a derivative.

`TableOcc.transpose` keeps the key's index and coefficient field. It swaps
the parameter class and uses `Index.fits_swap` on a representative to
verify the classical form and determinant conditions. The original
parameter witnesses `transpose_co`.

`Retained` records the enlarged parameter and ambient rank change.
`retained` obtains the latter by adding twice the same GL dimension to
both residual degrees. If the transposed residual group is split of rank
zero and the GL dimension is one, enlargement gives the split plane and
both factors of the GL dimension equal one. Otherwise `Restores.presentation`
constructs a one-block presentation whose residual key is exactly
`transpose` and whose GL entry is the original marked block. This equality
of keys preserves the parameter needed to recover the given occurrence.

There are two ways to obtain the enlarged parameter. `retained_of_range`
uses `StandardRange` with determinant agreement for ordinary groups.
`retained_of_pair` uses a construction adjoining two copies of any
conjugate self-dual block. In that case `CatalogConditions.good` applies
because enlargement preserves the family and changes degree by an even
number.
