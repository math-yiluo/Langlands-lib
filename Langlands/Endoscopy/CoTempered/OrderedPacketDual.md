# Detecting the signed Levi relation in opposite packet positions

`Langlands.Endoscopy.CoTempered.OrderedPacketDualStatement` gives two criteria
for the signed class relation used in `OrderedPacketPositions.AtClasses`.
They are internal consequences of the rational Aubert construction and the
choice of coefficients in the packet application of AGIKMS §6.5.

Let \(E\) be a rational realization and \(A,B\) finite length smooth complex
representations of its group. Suppose \(A\) is irreducible. Then
`E.IsAubertDual A.obj B.obj` is equivalent to the existence of an isomorphism
from `E.aubertAction.obj A` to \(B\). The sign in the class relation is
\((-1)^{|I|}\) for a support \(I\) of \(A\). If \(B\) is irreducible too, the
same relation is equivalent to `OrderedPacketDual.Detects E A B`, the
existence of a nonzero intertwiner from the rational Aubert image of \(A\)
to \(B\).

For packet classes \(y,c\) in presentations \(q,p\), fix a position \(D\)
and the rational opposite induction comparison. Put \(U,V\) equal to the
respective inducing coefficients. Then `AtClasses` is equivalent to the
following two conditional requirements.

* If \(p.t=1\), one has `D.Analytic` for the two full flips on \(U,V\).
  Its source identification already compares the Aubert image of the
  pullback of \(U\) along `D.k` with \(V\).
* If \(p.t\ne1\), a nonzero intertwiner from that image to \(V\) exists,
  using the Levi realization `D.P.realizeLevi D.m`.

The criterion applies separately at each pair of classes with the same
chosen position. It leaves the existence of the position and the indicated
analytic family or nonzero map as inputs.
