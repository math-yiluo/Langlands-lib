# The terminal cell at full inner rank

`Langlands.Aubert.General.RationalPointFamily.RationalTerminalCellIsoStatement`
uses the literal Levi, with $K$ the retained subset and $d=r-|K|$.
Let $p_K$ and $q_K$ be the standard and opposite normalized Jacquet
functors and $F$ the terminal quotient in degree $d$. For every finite-length
object $X$ of support rank $|K|$, the assertion requires the specific arrow

$$
\tau_X:q_K X\longrightarrow p_K F X
$$

to be an isomorphism. This arrow is `rationalTerminalCell` from
`General.RationalTerminalCell`, including the chosen longest lift, standard
cocharacter, opposite unit and conjugated terminal projection. The assertion
quantifies over all those lifts and cocharacters.

This internal target comes from `rationalRankFaceMap_isIso` in
`Twisted.RankFaceIso`. At this rank the inner Levi has terminal degree
zero by `faceLeviRootEquiv`, so the corresponding source on the intrinsic
Levi can be identified with opposite Jacquet restriction. Applying that
result to the displayed map requires comparing the chart and the two
formulas on the empty inner face, as well as supplying the exactness and
length hypotheses of the rank face result.
