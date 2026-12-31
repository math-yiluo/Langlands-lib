# Cuspidal quotients for ordered rectangular arrays

Let \(\rho\) be a cuspidal datum of rank \(r\). For a word \(x\) of
\(m\) nonnegative integers, `word` forms the `CuspidalWord` with labels
\(\nu^{x_k}\rho\) and total rank \(mr\), where \(\nu\) is the absolute
determinant. The induction attached to a cuspidal word uses a chosen
representative of each label. The product in `RectangleSwap` uses the
twists of a single representative. `word_iso_product` identifies them
by `cuspidalProductInducedIsoOfRepresented`.

Suppose \(m=bd>0\) and \(D\) is a product of \(b\) segment heads of
equal length \(d\), with bases \(\nu^{b-1-j}\rho\) in order for
\(0\le j<b\). Assume \(x_{dj+i}=b-1-j+i\) for \(0\le i<d\).
`ordered_spanning` proves three conclusions.

* The multiset of labels of `word` is the cuspidal content of the
  multisegment of \(D\).
* There is a surjection from the induction of `word` onto the induced
  product of the heads, spanning the space of intertwining maps.
* There is such a spanning surjection onto every further quotient
  presented by a surjective intertwining map from the product.

## Constructing the quotient

`ordered_members` proves equality of **lists**. The refinement of the
segment blocks into their members gives a flattened position for each
pair \((j,i)\). By `finSigmaFinEquiv_apply` its value is the sum of the
lengths of all preceding rows plus \(i\), hence \(dj+i\). The member in
this position is the twist by \(i\) of the base at \(j\), which has the
specified label by addition of twists.

`segmentHeadProductCuspidalQuotient` gives a surjection from the
induction of these members to the product of heads. The list equality
identifies the lengths and then the indexed families by injectivity of
`List.ofFn`. Changing representatives and using `word_iso_product`
now gives `ordered_quotient` for the product of the prescribed twists.

## Bounding the space of maps

For a position \(k\) in the reversed word, let \((t,i)\) index the
corresponding original position. If its entry is \(j+d-1\), then
\(b-1-t+i=j+d-1\). Since \(i<d\), we get \(j\le b-1-t\) and
\[
  k=bd-1-(dt+i)\ \ge\ d(b-1-t)\ \ge\ dj .
\]
This is `first_position`, the hypothesis needed by
`RectangleWords.upper_count`. Each segment has degree \(dr\), so the
upper Jacquet bound applies to the ordered product with the test tensor
of the reversed word. The two criteria `spanning_of_upper_count` and
`spanning_of_quotient` in `RectangleSpanning` give the spanning
properties for the product and its further quotients. `spanning_precomp`
transports them through the source isomorphism.

For the two transposed shapes, `word_reverse_rows_iso_columns` combines
the representative changes with `reverse_rows_iso_columns`. Thus the
spanning properties for the product of the short rows can also be used
with the reversed word of the two long rows.
