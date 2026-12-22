# Rank on a restriction with two exchanged supports

For a rational realization `E` of the subgroup \(H\) of index two in
\(G\), `E.restrictionRank t A` says that \(A|_H\) has finite length and
each irreducible subquotient has rational cuspidal series rank \(t\).
Both conditions enter the comparison with the complex of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix B, §§B.2–B.5.

Suppose a support model for \(A\) has first support \(B\), with
projection \(p\), and the other support is exchanged with it by
\(\epsilon\). The two maps
\[
  x\longmapsto p(x),\qquad x\longmapsto p(\epsilon x)
\]
are \(H\)-maps to \(B\) and its conjugate, respectively. They are jointly
injective by the identity expressing the sum of the complementary
projections. If \(B\) has finite length, so does the conjugate. Embedding
the restriction in their product proves finite length.

`Matches.restrictionRank_of_pair` uses the same two maps to detect each
irreducible subquotient in at least one of the factors. The rank of the
second factor follows from `Matches.conjugate_rank` when the rational
chart matches the connected complex. Thus the rank condition on \(B\)
suffices, even if \(B\) is reducible.

`OppositeChart.inside_restrictionRank` applies this argument to induction
from a Levi contained in \(H\). `OppositeChart.pair_restrictionRank`
handles induction from a Levi containing \(\epsilon\) when the inducing
representation already has two exchanged supports. In each case
preservation of finite length under connected normalized induction
supplies the finite-length hypothesis for the first induced support.
