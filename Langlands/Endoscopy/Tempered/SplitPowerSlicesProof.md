# Transport of the odd-power frame in split types B and C

`Langlands.Endoscopy.SplitBC.splitPowerSlices` proves
`SplitPowerSlicesStatement`, a specialization of the regular orbit
calculation for [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.4, pp. 188–189.

Write $B$ for the Gram matrix. Iterating $x^tB=-Bx$ gives
$(x^t)^l B=B(-x)^l$, so the odd powers remain in the Lie algebra.
The same transpose relation gives closure under commutators. The trace
pairing separates by `splitTrace`.

At any $x$ of maximal nilpotence index, apply `cyclicConjugacy` with
all initial simple coefficients equal to one. This writes $x$ as the
conjugate of a principal representative $y$ with nonzero simple
coefficients. `splitCentralizer` gives independence of the odd powers
of $y$ and identifies their span. Conjugation is an algebra equivalence
and takes these powers to those of $x$, preserving independence. Its
inverse sends every Lie element commuting with $x$ to one commuting
with $y$, so mapping the span forward proves the required inclusion.

Local compactness comes from `locallyCompact_points`. Second
countability passes from the matrix algebra to its unit group by the
open embedding `BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal`, and
then to the subgroup of points. The continuous adjoint
action commutes with scalars. `splitNilpotent` supplies conjugacy to
all nonzero square multiples. Finally, summing $2(2j+1)$ for $0\le j<n$
gives $2n^2$ by induction. These facts give the conclusion of
`matrixPowerSlices` with the identity linear functional on $F$ and all
weights equal to one.
