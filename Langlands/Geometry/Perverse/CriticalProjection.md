# Compact projection from a relative line

`le_lineShriek_of_critical` is a pointwise criterion for the middle perverse
upper bound in degree zero on $Rp_! B$, where $p$ is a relative affine line.
Choose a finite subset $F$ of the base containing the image of the critical
support of $B$. For each $x$ in $F$, `LineBoundAt` asks for an immersion of a
scheme through $x$ on which the compact pushforward of the restricted complex
has the required bound. The immersions may depend on $x$.

The proof first shows that these tests at **all** points suffice. Compact base
change identifies the restricted direct image and the direct image of the
restriction. The dimension comparison for immersions in
`le_at_image_of_le_pull` then gives the original stalk inequality.

For $x$ outside $F$, `immersionAvoiding` takes the reduced closure of $x$ and
removes the closures of the finitely many members of $F$ lying in it. The
result contains $x$ by antisymmetry of specialization. Its relative line
avoids the entire critical support. By `le_of_avoids_criticalSupport`, the
restriction of $B$ therefore has perverse degrees at most $-1$, and
`le_lineShriek` raises this upper bound by at most one. This proves the tests
outside $F$ and leaves just the stated hypotheses.
