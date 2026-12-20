# Descent of block equivalences to the row images

This module constructs, on one row, the equivalence of images that the right rectangle in
Theorem 3.4.2 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, pp. 72–73,
needs. It also proves that this equivalence is unique. The predicate it is written for is
`DescendsOnRows` in [`RightRectangleStatement`](RightRectangleStatement.md).

## Ranges of intertwining maps

`map_range_of_comm` and `subrepresentationEquivOfComm` are general. Let \(\varphi\) and
\(U\) be equivalences of representations and \(L',L\) intertwining maps with
\(\varphi\circ L'=L\circ U\). Then \(\varphi\) maps the range of \(L'\) onto the range of
\(L\), and its restriction is an equivalence of the two subrepresentations.
`subrepresentationEquivOfComm_rangeRestrict` says that this restriction sends
\(L'(x)\) to \(L(U x)\).

## Products of a row

Fix a row: a block shape \(D\), block data \(\rho',\rho\) on \(D\), equivalences
\(e_i\colon\rho'_i\to\rho_i\) and real exponents \(u\). The twisted product model
`twistedProductInduced` of \(\rho\) at \(u\) is identified with the induced
representation \(I_D(\rho,u)\) by `yEquiv`
([`BlockDiagonalRefinement`](../../Representation/NormalizedIntertwining/BlockDiagonalRefinement.md)).
`productEquiv` conjugates the induced equivalence `inducedBlockEquiv`
([`RightRectangleTransport`](RightRectangleTransport.md)) by these identifications.
`permutedProductEquiv` does the same for the data permuted by \(\sigma\), with the
permuted equivalences \(e_{\sigma^{-1}(i)}\). `productEquiv_apply` and
`permutedProductEquiv_apply` unfold them.

## The image equivalence

Let \(Q',Q\) be rational families for \((\sigma,\rho')\) and \((\sigma,\rho)\). The
hypothesis `hnat` of the next results is the naturality of their values at \(u\):
\[
 Q(u)\bigl(\Phi f\bigr)=\widetilde\Phi\bigl(Q'(u)f\bigr),
\]
as `normalizedValue_naturality` proves it for normalized values. Here \(\Phi\) and
\(\widetilde\Phi\) induce the \(e_i\) and the permuted \(e_{\sigma^{-1}(i)}\).

* `permutedProductEquiv_blockLocalValue` turns `hnat` into
  \(\varphi\circ V'=V\circ U\). Here \(V',V\) are the values `blockLocalValue` on the
  twisted product models (`blockLocalValue_apply` unfolds them), \(U\) is
  `productEquiv` and \(\varphi\) is `permutedProductEquiv`.
* `blockImageEquiv` restricts \(\varphi\) to the images `blockImage` of \(V'\) and \(V\)
  ([`RefinedLocalImage`](../../Representation/NormalizedIntertwining/RefinedLocalImage.md)).
* `blockImageEquiv_descends` states the defining property in the form used by
  `DescendsOnRows`. The equivalence sends the quotient `blockImageQuot` of
  \(y^{-1}(f)\) to the quotient of \(y^{-1}(\Phi f)\), with \(y\) = `yEquiv`. Since
  `blockImageQuot` is by definition \(V\) with its target restricted to the range, this is
  `subrepresentationEquivOfComm_rangeRestrict` combined with `productEquiv_apply`.
  `blockImageIncl_blockImageQuot` records the same definition from the other side: the
  inclusion of the image after the quotient map is \(V\).
* `blockImage_equiv_ext` gives uniqueness. Two equivalences of the images that agree on
  all such quotient vectors are equal, because `blockImageQuot` is surjective
  (`blockImageQuot_surjective`) and `yEquiv` is bijective.
