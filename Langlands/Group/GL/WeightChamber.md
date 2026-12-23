# Norm bands for integral block weights

`Langlands.GeneralLinear.BlockShape.WeightChamberStatement` specializes
the power tests to the integral weights of a central translation.
The motivation is the comparison of central translates in Xu,
*On the cuspidal support of discrete series for p-adic quasisplit Sp(N)
and SO(N)*, Appendix C. The norm inequalities here are an internal
matrix criterion.

Let \(r=\|\pi\|\) with \(0<r<1\). For \(-M\le m\le M\), an entry \(t\)
is in `NormBand` at \(m\) if
\[
 r^{2m+1}<\|t\|<r^{2m-1}.
\]
Omit the lower bound at \(m=M\) and the upper bound at \(m=-M\).
The bands are disjoint, inversion reverses weights and the zero band
contains all entries of norm one. The factor of two in the exponents
allows integral powers at the separating thresholds.

Use strictly decreasing block weights between \(M\) and \(-M\).
Each weight above \(-M\) must have a later block and each weight below
\(M\) must have an earlier block. These conditions also allow the empty
shape. For \(i<j\), `WeightChamber` imposes both power tests with scales
\(\pi^{1-2w_i}\) and \(\pi^{-1-2w_j}\). The two choices keep the thresholds
next to their respective weights even when a weight is absent between
them. This is useful for comparing a torus with reciprocal pairs to one
with an additional central coordinate.

The chamber is stable under Levi conjugation. Every ambient transporter
between chamber elements belongs to the Levi, and conjugation by powers
of a chamber element contracts the upper unipotent radical. On a diagonal
matrix chamber membership is exactly the norm test in each prescribed
block. If \(xg=gD\) with \(x\) in the chamber and \(D\) diagonal, every
nonzero entry \(g_{pq}\) assigns \(D_{qq}\) to the band prescribed in
row \(p\), and there is a permutation realizing the assignments.
