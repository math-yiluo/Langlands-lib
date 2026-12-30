# Restricting an Arthur twist to the irreducible Weil constituent

This calculation connects the change of character in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin §1.6 with the two strings of a general linear block in §1.10. It applies to `TensorCatalog` over the local Weil group of a nonarchimedean field. The tensor coordinates and the hypotheses on the packet table are inputs.

`TwistAt` specifies the homomorphism on the Weil group for one catalogue character. For every block it requires equality of the twisted Arthur class with the class assigned to the new block, including the dimension. `TwistAt.restrict` evaluates at the identity in both special linear groups. Invariance of trace under conjugation and the scalar action give multiplication by the specified homomorphism.

For a simultaneous `CommonTwist`, `deligne_twist` obtains preservation of the Deligne length. The exchange of the two special linear factors commutes with twisting by `BlockModels.interchange`, using the independence of the block characters at the base key given by `starCatalog`. Apply invariance of the Arthur length to the exchanged block.

`weilRow_coordinates` reads off the Deligne length and Weil trace of the positive-dimensional row. By the tensor character formula the restriction of the full character to the Weil group equals this trace times both string lengths. Both lengths are positive and preserved by the twist. In `weilRow_twist` they cancel from the trace identity. The dimensions give equal Weil ranks. `WeilRow.twistBy_of_trace` identifies the Weil classes by irreducible character comparison, applied to the character twist of the first row.

`exists_weilRow_twist` chooses one block to certify continuity of the common Weil character, then transports that character to the field using the specified reciprocity candidate. The resulting quasi-character works for all blocks. Its identification with a prescribed character in matrix coordinates requires a compatibility condition on the pullback.
