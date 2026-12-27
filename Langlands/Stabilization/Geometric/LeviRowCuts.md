# Recovering bounds from local orbital rows

The stable maps in Arthur, *A stable trace formula III*, §3, pp. 39–40, require almost compact representatives on the Levi. `LeviFullEpsilon` asks for ordinary orbital preimages with suitable bounds. At a finite place these hypotheses can be tested on the new rows themselves when the rows respect height modulo central translations.

## Cutting the rows

Let \(P\) be a predicate on the ordinary orbital arguments. `RowCut` says that \(P\) is constant on the support of each finite row. `InsideRows` requires that every argument in the support of a row with nonzero value satisfies \(P\). Suppose the ordinary orbital quotient admits the operation of multiplying values by the indicator of \(P\).

`insideRows_iff` proves that `InsideRows` is equivalent to the existence of an ordinary preimage supported on \(P\). Choose any preimage by surjectivity and cut it. Rows inside \(P\) are unchanged. For a row meeting the complement, the original value is zero by hypothesis and all terms after cutting are zero by `RowCut`. Conversely, for a preimage supported on \(P\), any row meeting the complement vanishes by the same finite sum argument. In particular, the proof allows cancellation and empty rows.

## Application at a finite place

`inHeights` takes one set of heights on each component and saturates it under the image of the local central torus. `cut_heights` realizes the indicator on orbital classes by applying `saturatedCut` to each component of a representative. Central saturation preserves equivariance. `respectsHeights_of_translate` proves compatibility with every such cut when the arguments in each row have the same component and their heights differ by central translation.

Under this compatibility, `finite_rows_iff` characterizes the compact preimage condition by finite sets of heights modulo the centre on each component. `projected_rows_iff` characterizes the distinguished preimage condition by compact sets in the ambient character duals. For the latter proof the cuts are the inverse images under `ambientHeight`, saturated by the centre. Membership in this saturation means that some central translate has ambient height in the compact set. Thus only the values and supports of the finite rows enter the two criteria.
