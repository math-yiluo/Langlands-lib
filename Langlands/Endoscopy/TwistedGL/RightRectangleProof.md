# Descent of the block equivalences and the right rectangle

`rightRectangle` proves [`RightRectangleStatement`](RightRectangleStatement.md). This is
the functoriality and image argument in Theorem 3.4.2 of Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, pp. 72–73. The argument rests on one fact: normalized
operators are natural under equivalences of the blocks (`normalizedValue_naturality` in
[`RightRectangleTransport`](RightRectangleTransport.md)). The row images and the upper
square come from [`RightRectangleRows`](RightRectangleRows.md) and
[`RightRectangleSquares`](RightRectangleSquares.md).

Throughout, \(B\) is the outer block shape with refinement \(S\), and \(\delta'_g,\delta_g\)
are the primed and unprimed data of row \(g\). The \(e_g\) are the given block
equivalences, \(v_0\) the real exponents, and \(Q'_g,Q_g\) the normalized presentations of
the row reversals, regular at \(v_{0,g}\) (`RegularRows`).

## Descent to the row images

`rowValue_naturality` applies `normalizedValue_naturality` to the row reversal
`Fin.revPerm` of row \(g\) at the exponents \(v_{0,g}\). By regularity, the values of
\(Q_g\) and \(Q'_g\) there are normalized values.

`existsUnique_descendsOnRows` proves the first assertion of the statement. On row \(g\),
`blockImageEquiv` turns this naturality into an equivalence of the row images, and
`blockImageEquiv_descends` shows that the family descends (`DescendsOnRows`). Any other
descended family agrees with it on all quotient vectors, so it is equal by
`blockImage_equiv_ext`.

## The lower square

Fix a descended family \(b\) of equivalences of the row images. Let \(q',q\) be the two
`rowQuotient` maps at zero outer shift and \(\Phi_1\) the map `induceBlocks` of
`firstEquivalences`. Let \(\Phi\) be the map `induceBlocks` of \(b\) at zero.

* `rowQuotient_refinementSourceEquiv`: by its definition in
  [`StandardQuotient`](StandardQuotient.md), `rowQuotient` is `localImageQuotMap`
  ([`RefinedLocalImage`](../../Representation/NormalizedIntertwining/RefinedLocalImage.md))
  after the inverse of `refinementSourceEquiv`. Precomposed with `refinementSourceEquiv`,
  it is `localImageQuotMap`.
* `localImageQuot_productEquiv` rewrites the descent property of \(b_g\) as an equality of
  intertwining maps on the twisted product of row \(g\): the row quotient after
  `productEquiv` equals \(b_g\) after the primed row quotient.
* `localImageQuotMap_productEquiv` induces these equalities over \(B\) at zero, by
  `inducedBlockMap_comp`.
* `firstEquivalences_refinementSourceEquiv` is `refinementSourceEquiv_naturality` at zero
  outer shift, written with \(\Phi_1\).
* `rowQuotient_naturality_refined` combines the three previous lemmas on vectors of the
  form `refinementSourceEquiv x`. `rowQuotient_naturality` is the lower square
  \(q\circ\Phi_1=\Phi\circ q'\), since `refinementSourceEquiv` is surjective.

## The rectangle

`rightRectangle_of` derives `RightRectangle` from the two squares. The three horizontal
maps are induced from block equivalences, so they are bijective by
`inducedBlockMap_bijective`. The rectangle \(qA\Phi_2=\Phi q'A'\) is the upper square
followed by the lower square applied to \(A'f\). `rightRectangle_of_descends` supplies the
upper square `reordering_square` for the equivalences `firstEquivalences` and the lower
square `rowQuotient_naturality`.

`rightRectangle` assembles the statement. Descent is `existsUnique_descendsOnRows`. For a
descended \(b\) and a reordering value \(A\) of the unprimed data,
`isReorderingValue_existsUnique` gives a unique reordering value \(A'\) of the primed data,
and `rightRectangle_of_descends` gives the rectangle for every such \(A'\).

The proof uses neither Whittaker normalization nor the identification of the twisted
blocks. As in the statement, any block equivalences are allowed.
