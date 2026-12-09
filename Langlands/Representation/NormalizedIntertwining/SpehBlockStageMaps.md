# Inner induction maps for reversed Speh segments

Mœglin and Waldspurger use the image of the normalized reversal inside each
segment to realize the induced Speh representation \(I(J,t)\) inside the
induction of the fine factors in the order obtained after the internal
reversal (*Le spectre résiduel de GL(n)* (1989), §I.8, p. 634, and the
diagram of §I.11, p. 641). In the Library's segment diagram
(`SquareIntegrableSegmentDiagramStatement`) this fine induction is the target
of \(H_2\), the within-segment reversal, and the source of the ambient
operator \(H_6\) for the outer permutation \(\sigma\), whose restriction to
\(I(J,t)\) defines the restricted operator \(N_\sigma\). The maps here take a
chosen inclusion of each centered representation into the induction with
increasing exponents.

Undoing the sorting and reversing within a segment sends its position
\((i,c)\) back to \((i,c^{\mathrm{rev}})\). The coefficient there is the
square-integrable representation of segment \(i\), twisted by the centered
exponent indexed by \(c^{\mathrm{rev}}\) plus the center parameter of
segment \(i\). At center zero, equality of these rank-transported factors
identifies the inner induction with the target of the local normalized
reversal. `fixedReversedSegmentStageMapsOf` transports each chosen inclusion
along this equality, together with its injectivity.

`reversedSegmentTensorRegroup` uses the rank-aware refinement and the same
equalities of inner Levi representations. On pure tensors it retains each
occurrence in its segment and position. After this regrouping, the fixed
coefficient map is the tensor of the centered inclusions evaluated at the
identity. This formula determines the induced refinement map pointwise.

The determinant shift changes every fine parameter in segment \(i\) by its
center \(t_i\). It preserves injectivity and leaves evaluation at the
identity unchanged, so the induced embeddings use a fixed coefficient
map as the centers vary.
