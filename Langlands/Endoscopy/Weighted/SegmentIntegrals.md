# Scalar integrability for segment weights

This is a consequence of the volume formula `leviFaceWeight_segment`.
It isolates the analytic input for the transverse contribution of
Halleck-Dubé, Lemma 16.22 (pp. 163–164), also when a local height family
is projected to global directions as in Remark 16.10 (p. 153).

For each class with density $f$, let the negative heights be a positive
orthogonal family on its support. Suppose the vertices are almost everywhere
there the two endpoints of a segment with displacement $t x$ for a fixed
vector $x$ and a nonnegative scalar function $t$. `SegmentData` requires
an s-finite measure and integrability of $f$ and $tf$ in each class.

`SegmentHeights.faceTerm_eq` identifies the integrand almost everywhere.
The bottom face gives $f$. A relative line containing $x$ gives
$tf\lVert x\rVert$. All other faces give zero. The first case uses the
point volume and the other cases use `leviFaceWeight_segment`. Each face
space occurs in the Levi interval by `LeviRootRow.interval`. This proves
admissibility for every face. The expression depends only on the Levi,
so integrating it also proves descent. `SegmentData.toLeviBlock` takes a
face integral for each Levi and supplies both proofs.

In the opposite direction, given a `LeviBlock` with segment heights and
a relative line containing $x\ne0$, `LeviBlock.segmentData` obtains
integrability of $tf$ from that line by cancelling the positive length.
For a constant family `LeviBlock.constantData` uses the segment of length
zero with identically zero parameter. These statements require no choice
of a relative line on the space to which heights are later projected.
