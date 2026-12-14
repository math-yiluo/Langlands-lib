# Extension level in the relative product

The product comparison for the integral charts of Clozel (1990), §6.1, pp. 282–285 and Kottwitz (1986), §4, pp. 249–250 uses two descriptions of the extension level. One tests geometric matrices, the other tests the matrices of each relative factor. This module derives their equivalence for the common multiplier subgroup.

`tensorEntries` reassembles the field coordinates into the tensor algebra at each CM completion. It preserves base scalars by the formula for a pure tensor with right entry one. `geometricEvaluation` then evaluates this tensor algebra at a geometric label using the chart place embedding and the given embedding of the extension. Tensor induction shows that evaluating each entry gives the geometric matrix.

To show that the evaluations separate coefficients, use the inverse matrix equivalence to realize any family of coefficients as a family of constant-entry matrices. Injectivity of the geometric coordinates recovers these matrices, and the positive matrix size provides an entry from which to read the coefficients. `chart_integral_iff` now gives `extension_order` entry by entry. Applying this comparison to a unit and its inverse proves `upperEquivalence_level`.
