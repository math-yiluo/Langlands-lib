# A common ray from the absolute Lie discriminants

`Langlands.Endoscopy.Tempered.DiscriminantRayStatement` is a criterion
for `CommonRay` in the regular orbital comparison of AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*,
Appendix D.3–D.4, pp. 183–189. It is derived from the definition of
the discriminant in `Langlands.Endoscopy.Weighted.HyperspecialUnit`.

In a finite-dimensional Lie algebra \(Y\) over a nonarchimedean local
field \(F\), let \(D(x)\) be the determinant of \(\operatorname{ad}x\)
on \(Y/\ker(\operatorname{ad}x)\). Use the residue-normalized absolute
value on \(F\). In `OrbitRow.SquareShift A B d a` a bijection of terms
sends \(x\) to \(a^2x\), with \(a\in F^\times\). The quotient by the
kernel at \(x\) has dimension \(d\). Both terms have the same stabilizer,
measurable space and quotient measure, recorded by `OrbitTerm.quotientMeasure`.
The weights are \(w|D(x)|^{1/2}\) and \(w|D(a^2x)|^{1/2}\) for the
same \(w\), which can depend on the term.

Consider two indexed families of rows on two Lie algebras with group
actions commuting with scalar multiplication. Fix an index \(q_0\) and
a unit \(s\). For all sufficiently large \(n\), suppose there is a
common index \(q\) giving a square shift by \(a=s^n\) from \(q_0\)
in both families, with dimensions \(d,d'\) respectively. Then the two
families satisfy `CommonRay` at \(q_0\). Identifying the rational
classes and verifying unchanged residual weights and quotient measures
for a particular transfer remain hypotheses.
