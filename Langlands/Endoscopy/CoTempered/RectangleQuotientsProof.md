# Two transposed Tadić rectangles as cuspidal quotients

`rectangleQuotients` proves `RectangleQuotientsStatement`. For the given
cuspidal datum \(\rho\) of rank \(r\) put \(R=\nu^{-a/2}\rho\), where
\(\nu\) denotes the absolute determinant. The word of exponents on \(R\)
is
\[
  W=(1,\ldots,a,\ 0,\ldots,a-1).
\]
The first given Langlands head identifies the ambient rank as
\(2(ar)=(a+a)r\) by `tadicMultisegment_rank_eq_of_isLanglandsHead`.
This allows us to use the word, the ordered products, and the second
head on the same general linear group.

## The ordered products

The proof treats \(b\) rows of length \(d\) with \(b+d=a+2\) together.
For row \(j\), indexed from zero, the base exponent on \(\rho\) in
`spehSegments` is
\[
  \frac{b-1}{2}-j-\frac{d-1}{2}
     =-\frac a2+(b-1-j).
\]
Thus the base is the twist of \(R\) by the reversed row index.
`exists_data` uses `tadicSpehSegmentDatum` at rank \(b(dr)\), carrying
along the multisegment identity, precedence order and segment head
properties. The rank equality in this lemma allows the same datum to
be used at rank \(mr\) whenever \(bd=m\).

`tadic_spanning` applies `RectangleWords.ordered_spanning` to these
data and any word whose entry in position \(dj+i\) is \(b-1-j+i\).
This identifies the cuspidal content and produces a spanning surjection
onto the induction of the ordered segment heads. The underlying
multiplicity argument bounds the count of the reversed tensor in the
upper Jacquet module and uses second adjointness. The bound passes to
quotients, so `OrderedModel.head` supplies the surjection needed to get
a spanning map onto any given Langlands head of the label.

## Using a single word

For \((b,d)=(2,a)\), `rows_entry` gives the entry formula for \(W\).
By `rows_reflect`, entries in opposite positions sum to \(a\). Subtracting
\(a/2\) from both exponents exhibits the required opposite twists of
\(\rho\).

For \((b,d)=(a,2)\), `columns_entry` gives the formula for
\[
  V=(a-1,a,\ a-2,a-1,\ \ldots,\ 0,1).
\]
The isomorphism `word_reverse_rows_iso_columns` identifies the induction
of the reversal of \(W\) with that of \(V\). It uses the commutations
of nonadjacent twists in `RectangleSwap`. Precomposition by this
isomorphism transports the spanning surjections to the second ordered
product and to its given head, completing the three assertions about
intertwining maps. The same formulas include \(a=1\).
