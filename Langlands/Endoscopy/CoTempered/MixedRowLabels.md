# The diagonal and source labels of the mixed block

For the segment used to realize a mixed block, `SegmentRow.diagonalLabel` is the multisegment of the diagonal induction. It consists of the wider segment and, when nonempty, the narrower one as in `Diagonal.label`. `sourceLabel` is the length-two Speh multisegment. These record the labels needed on the original side of the mixed comparison of AGIKMS, Proposition 4.5.2 and Corollary 4.5.3 (pp. 94–96).

`OrderedModel.tempered` proves temperedness of a positive-rank induction of centered segment heads. Each head is unitarizable by the length-one case of the unitary Speh result. Hence the special quotient is square-integrable by the unitary criterion. Square-integrable block induction gives temperedness of the product, which is transported along the model isomorphism.

`RowModels.ofLabels` uses this result and the two identification lemmas for ordered products. Irreducibility identifies the left model with the diagonal row. Regular uniqueness identifies the middle model with the standard module used by the source normalization.

For a centered segment, `orderedKernel` uses the common zero center to check precedence order, and `orderedMiddle` uses the order of the linked pair. `kernelEquiv` and `singleModels` then apply the identifications to the isolated block. For `familyModels`, a residual head with centered label gives a further ordered product. No diagonal segment precedes a residual segment. The same holds for each shifted segment of the middle because its center differs from zero by only one half. Concatenating the ordered products and transporting rank proves the required identifications with the sums of the labels. These results take the stated Langlands head labels as hypotheses.
