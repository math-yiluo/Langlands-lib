# The common outer parabolic of a signed maximal step

In the reduction of AGIKMS v3, §§2.1–2.3, two consecutive positions are treated by induction in a common larger parabolic. This module computes a common cocharacter for the signed block model. The actual relative roots are assumed to have the block pairings of `RationalWeyl.BlockPairings`, as in the split classical calculations.

Write \(t,e\) for the cocharacters on the two sides and \(r\) for the label of the maximal move from \(v\) to \(\sigma\). Let \(a\) and \(b\) be its signed evaluations at the respective block weights. The inversion formula gives \(a>0>b\). The integral cocharacter
\[
W=(-b)t+ae
\]
annihilates every multiple of the crossing label. Every other block label has nonzero values of the same sign on both sides. Thus a relative root pairs positively with \(W\) exactly when it pairs positively with both \(t\) and \(e\), and likewise for negative pairings. The zero pattern includes roots of the common Levi. The two lists of strictly decreasing positive weights can be chosen independently.

`BlockPairings.nested_wall` applies the nonnegative root criterion for parabolic inclusion and the zero root criterion for centralizer inclusion. Both pairs with the wall cocharacter are compatible nested dynamic parabolics at the given maximal split torus. No faithfulness of the block assignment is required, so a wall may introduce no new roots. Strictness or a relative rank increase would require a further hypothesis in that generality.
