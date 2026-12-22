# Transport of normalization to the compact packet diagram

`MainDiagram.packetDiagram` proves `PacketDiagramStatement`, the
conditional comparison for the packet series in AGIKMS, Theorem 6.5.1,
pp. 114–118.

For a residual class \(c\), the normalized packet action gives a
bijective self-map for the word changing the sign of the single
block. `IsBlockModel.paired_bijective` uses the equalities of the
ambient group, GL representation, parabolic and lift to identify the
operator with the binary one. The self-map identity of `oneBlock`
conjugates the packet action by the equivalence evaluating the GL
tensor. Injectivity and surjectivity both transfer to the paired map.

Let \(S\) identify the compact source with the binary induction and
let \(E\) be the extension from the translated series followed by
\(S\). The compact value equation identifies \(F(0)\) with the
normalized map. `maximal_selfMap` therefore gives
\[
  E F(0) = A_{\rm paired} S .
\]
Both coordinate changes are equivalences, so `PacketCompact.bijective`
transfers bijectivity to \(F(0)\). The extension enters this equality
once.

Finally `MarkedInput.diagramOfInjective` applies with the injective
part of this result. Its binary identification witnesses the selected
specialization, criterion, test and full comparison for the fixed
bottom arrow. The argument uses the packet and `MarkedInput`
hypotheses in the statement.

`packetTests` applies this comparison to each residual occurrence at
an arbitrary packet key. The supplied scalar equation is used at the
same mark as the compact diagram. The identification of the paired
operator there gives `StarAt`, and the implication in the diagram
gives `StarTest`. Together these are the witnesses for `HasStarTests`
in the reduction of Corollary 6.5.2.
