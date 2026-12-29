# Determinant twists of centered blocks

The ordered changes of character in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin §1.6 act on the general linear blocks used for §1.10. The purpose of this calculation is to pass from the irreducible Weil constituent to the entire general linear block. It uses the actual two strings of `BlockStrings` over a nonarchimedean field.

For a Weil row with Deligne length $m+1$, `centered` shifts the segment starting at the assigned supercuspidal class by $-m/2$. `spehLabel` takes the multisegment of translates of this centered segment through the decreasing centered Arthur string.

Under supercuspidal determinant compatibility, `WeilRow.discrete` places the segment head of `Matches` in the discrete series. The real twist theorem for segment heads identifies its centered segment. Choose a Speh representation for this datum. Uniqueness of the irreducible quotient identifies the supplied quotient with it. The segment parameter theorem for Speh representations and transport along that isomorphism give `spehHead`.

`TwistBy` asks for equal Weil ranks and Deligne lengths and equality of the second Weil class with the twist of the first via the specified reciprocity map. Under supercuspidal twist compatibility, `TwistBy.label` identifies the underlying segments by `AssemblyUniqueness.segmentOf_eq_of`. The character twist commutes with centering and with forming the Speh multisegment. Finally `characterTwist_forward` takes the determinant twist of the first head to a head of the second multisegment. Uniqueness for multisegment heads gives `TwistBy.equiv` on the common matrix group. Identifying the two rows and choosing compatible matrix coordinates for given packet models are separate steps.
