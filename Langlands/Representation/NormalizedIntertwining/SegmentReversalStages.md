# Induction in stages after internal reversal

Permuting the fine blocks by the internal reversal preserves their ranks and
representations at each position. The parameter at position \(j\) in
segment \(i\) becomes \(a_{i,k_i-j}+t_i\). Transport along these equalities
identifies the target of the reversal with the fine model for the reversed
offsets. In `segmentReversalTensorEquiv_tprod`, pure-tensor entries given
in the two shapes agree by heterogeneous equality at each matching position.

The target equivalence then applies induction in stages with those offsets.
Its inverse evaluates the inner functions at the identity and flattens their
tensor. The tensor is transported back to the permuted shape at each group
element, so the resulting inverse map on the compact charts is independent of
the segment centers \(t\). This is the target comparison for the internal
reversal of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §I.8.

The local target comparisons use the same shape transport on each segment.
After transporting the permuted tensor factors, the fine reversal and
regrouping agree with regrouping followed by reversal in each segment.
On a pure tensor both maps send the factor at \((i,j)\) to the factor at
\((i,k_i-j)\). This identity gives the corresponding inverse formula
on tensors of local integral values.
