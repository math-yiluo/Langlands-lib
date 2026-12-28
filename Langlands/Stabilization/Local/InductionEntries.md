# Entries of the twisted induction kernel

Let \(L\) be a source Levi chart over a nonarchimedean local field of
characteristic zero. Write \(i,j\) for the ordinary and twisted Levi
embeddings, \(\alpha\) for the ambient twist, \(r\) for the positive
square root in the chart, \(U\) for its unipotent radical and \(K\)
for its compact subgroup. For a compact locally constant test \(f\)
on the ambient group, `Values` prescribes
\[
 B(x,k)(m)= r(m)\int_U f(x^{-1}j(m)\alpha(uk))\,du.
\]
The argument \(x\) runs over the whole group, \(k\) over \(K\), and
\(m\) over the Levi.

`InductionEntries.Statement` asserts that these entries exist uniquely
as Schwartz–Bruhat functions of \(m\). One compact open subgroup \(J\)
works uniformly for right multiplication on \(x\) by \(J\) and on
\(k\) by \(J\cap K\). For Levi points \(b,m\) and \(a\in U\),
\[
 r(bm)=\frac{r(b)}{r(1)}r(m),\qquad
 B(i(b)ax,k)(bm)=\frac{r(b)}{r(1)}B(x,k)(m).
\]
The diagonal recovers the normalized constant term
\[
 f_L(m)=\int_K\omega(k)B(k,k)(m)\,dk.
\]
The factor \(r(1)\) allows a nonidentity twisted origin. The compact
character occurs in the diagonal integral and is excluded from the
definition of \(B\).

This test function calculation is derived from the normalized section
formula in Waldspurger, *La formule des traces locale tordue*,
arXiv 1205.1100v2, §2.5 (3), p. 37. It separates the unipotent integration
from evaluation on the inducing representation. The constant term
uses `ParabolicChart.constant` with the chart's measures.
