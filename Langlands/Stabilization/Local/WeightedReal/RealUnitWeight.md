# Real equisingular integral at the full Levi

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), II.1.2, printed pp. 185–186, fix the measure of the
relative space by a positive definite form and use the weight in the
equisingular integral. V.1.3, p. 474, takes up this definition over
\(\mathbb R\). `RealUnitWeightStatement` compares `equisingularJ` with
`GeometricTransfer.ArchIntegrals.source` for \(\tilde M=\tilde G\) on
strongly regular elements, in the convention of I.2.4, p. 34.

## Formula

Use the same twisted chart in the two copies of the group. For a
strongly regular point \(p\), let \(H_p\) be the real points of the
algebraic identity component of its twisted centralizer. The group and
centralizer measures are those of `SourceData` and `ArchIntegrals.Neutral`.
The latter includes compatibility with the full stabilizer measure via
counting measure on the rational components. Write \(d\nu\) for the
resulting quotient measure on \(H_p\backslash G(\mathbb R)\).

With \(A_p=d(\operatorname{Int}(p)\theta)\), write \(D(p)\) for the
absolute value of the determinant of \(1-A_p\) modulo its kernel.
The first assertion identifies its positive square root with the factor
computed by `realDiscriminantRoot` using the semisimple part of \(A_p\).
The second asserts equisingularity and, for every compact smooth test,
\[
 J^{\tilde G}_{\tilde G}(p,\omega,f)
 = dV(\mathfrak a_G^G)\,D(p)^{1/2}
     \int_{H_p\backslash G(\mathbb R)}
       \omega(g) f(g^{-1}p\theta(g))\,d\nu(H_pg).
\]
Both sides use the zero convention for a character nontrivial on \(H_p\).
The right side is expressed in Lean as the mass times the normalized
source form. Its full stabilizer presentation includes the rational
component index. The hypothesis `ArchIntegrals.SourceConverges` gives
integrability for that presentation. The Endoscopy construction
`ArchIntegrals.source_converges` supplies it from the archimedean orbital
statement in the finite-dimensional Lie group setting.

## Coordinates

`fullLeviChart` takes the identity embedding and origin \(1\).
`regularCentralizer` uses the model in the neutral measure data.
`fullLeviStabilizer` checks that the identity embedding leaves the subgroup
unchanged, so `fullLeviMeasure` transports the same quotient measure.
The height space is `centralSpace R`, and its relative space is zero.
The convex hull of the projected negative heights is the whole singleton.
Thus its volume records only the chosen Haar mass \(dV(\mathfrak a_G^G)\),
which is \(1\) for the Euclidean measure of II.1.2. The comparison is
at the elementwise level and makes no assertion here about the recursive
stable or endoscopic sums.
