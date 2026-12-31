# Inversion on a real regular class

`RealTransferBlock.Statement` implements the inversion used in the first
reduction of Mœglin–Waldspurger II, X.3.5, pp. 1164–1165, in the
full-centralizer coordinates of `RealKey`. The finite calculation is
derived from the two directions of transfer in I.4.9 (4)–(5), vol. I,
pp. 91–92.

`Target.key` keeps the source Levi, measures on it, constant term,
insertion and evaluation fixed. It supplies the new norm correspondence,
compatible measures, factors and representatives. In `Block`, one row
from each such chart uses the same set \(C\) of rational representatives.
The indexing set \(J\) is finite and nonempty. For each distinct pair of
columns a permutation of \(J\) must multiply their factor ratio by a
fixed scalar different from one.

For \(a\in C\) let \(A_{ja}\) be the coefficient in `RealKey.Data.value`.
It is the absolute twist determinant times the auxiliary transfer factor
times the square root of the source discriminant with moving torus
removed. In these coordinates the inverse on the image is

\[
    y\longmapsto |J|^{-1}\sum_{j\in J} A_{ja}^{-1}y_j .
\]

Only a left inverse is asserted, so equality of the two cardinalities
is unnecessary. The first conclusion applies to any class in the almost
compact invariant quotient. In the second, applying this formula to the
transferred insertions gives the endoscopic weighted value minus the
ordinary one, for every decomposition of the point. The third states
that agreement on all representatives, including existence of the
decompositions, is equivalent to vanishing on all selected rows for the
given test. The hypotheses on the comparison, integral links and quotient
are collected in `RealKey.Inputs`. Construction of separating families
of rows for individual classes is a further geometric question.
