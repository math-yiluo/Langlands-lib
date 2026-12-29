# Projection of a transported Kostant section

Fix a Kostant pair $K$, a frame $s$ on a test scheme $T$ and a split
characteristic $x$ over $T$. Write $c$ for the characteristic in the
twisted base given by `splitBaseFrame` and $i$ for
[`K.sectionGroupIso s x`](TwistedCentralizerStructureProof.md). For a
section $z$ of the split regular centralizer pulled back along $x$,
`ToralTwist.KostantPair.sectionGroupIso_projection` computes the ambient
point of $i(z)$. Reading that point in the inverse group frame gives the
same underlying scheme morphism $T\to G$ as projecting $z$ through the
split regular centralizer inclusion.

For any action, `inclusion_projection` factors the projection of a fibre
inclusion through the universal stabilizer and its map `stabGroup` to the
acting group. This follows by computing the first projection of the
pullback of the stabilizer homomorphism. Hence the comparison from two
successive pullbacks of the stabilizer to a single pullback preserves the
ambient projection (`iterated_projection`). Applying this equality to a
section transported by the inverse gives `iterated_projection_inv`.

The isomorphism $i$ first compares pullbacks on the split side, then
applies `centralizerIso` at $\epsilon(x)$ and finally inverts the pullback
comparison on the twisted side. The equality `K.section_frame` identifies
the twisted Lie point with the section value at $c$. Expanding
`K.groupElement`, the inverse comparison formula removes the last step of
$i$ from the projection. The [stabilizer frame identity](CentralizerSectionFrame.md)
then expresses the result in the group frame. Cancelling the frame with
its inverse and applying the forward comparison formula on the split side
proves the assertion.
