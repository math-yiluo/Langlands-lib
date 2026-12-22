# Proof of the two full-group exponent implications

`componentTransfer` proves `ComponentTransferStatement` under its two
respective compatibility hypotheses. Van Dantzig's theorem supplies the
nonarchimedean group structure for the ambient group, and openness gives
local compactness of the index-two subgroup.

Start with an occurrence of real exponent $s$ at a specified full maximal
proper parabolic $P$. The forward implication of
`ClassicalLevi.Component.occursTwist_iff_constituent` gives an irreducible
subquotient $X$ of the restriction and an occurrence of the same twist at
$P\cap H$ for $X$. This step uses the chart of the intersection. It applies
whether the restriction is irreducible or decomposes.

* Under `TemperedRestriction`, $X$ is tempered in the rational chart.
  `CutData.exists_exponent_of_occursTwist` gives $0\le s$, proving
  `CasselmanNonnegative`.
* Under `AubertRestriction`, choose an irreducible subquotient $Y$ of the
  dual restriction with the signed rational Aubert identity for $X,Y$.
  Opposition supplies a full maximal proper partner $Q$ and a chart at
  $Q\cap H$. `CutData.reflect` gives exponent $-s$ there for $Y$. Now
  use `occursTwist_iff_constituent` in reverse at $Q$ to lift that exponent
  to the full dual, proving `AubertExponentReflection`.

The two cuts on $H$ need not be maximal. The proof uses the admissibility
and finite length of the relevant Jacquet modules furnished by the charts.
The full admissibility hypotheses of the second implication need no separate
use once the stated compatibility is given.
