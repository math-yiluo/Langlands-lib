# Orbital representatives for central projection over the real field

`OrbitalCentralReductionStatement` combines the orbital case of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1
(2016), V.2.1 (6), pp. 496–497 with the finite averaging and restriction
of tests in II.1.10 (4)–(5), pp. 214–215.

Use a geometrically inner real chart. Write \(M\) for `realOrbital` and
\(W\) for `realGeom`. We use `RealAdjointFiberStatement` for every twist and
characteristic polynomial of the derived group and
`Transfer.Archimedean.OrbitalStatement` for convergence of the regular
orbital integrals.
Both statements enter as explicit premises. The orbital case also requires
absolute convergence on all neutral orbital data. Let \(C\) be a subgroup
of the real centre, and \(\Delta\) its
intersection with the real points of the derived group. The transpose
\(L(c)\) acts by pulling tests back along \(x\mapsto cx\). For the MW
auxiliary character \(\lambda_\natural\), take
\(\chi=\lambda_\natural^{-1}\) in this convention.

For the spans \(R\) of the relations \(L(c)\delta-\chi(c)\delta\), one has
\(M\cap R_W=R_M\). Each \(\delta\in M\) is congruent modulo \(R_M\) to
an orbital form \(\varepsilon\) transforming by \(\chi\) on \(\Delta\).
It depends only on the test values along a finite union \(S\) of derived
cosets, distinct modulo \(C\). This last assertion uses the order zero
result `RealOrbitalOrderStatement`.

`regularSumKernel` intersects the kernels of all regular sums over
transversals of rational orbits in each geometric class. The summands
are the raw regular integrals `realSourceForm` with the given source
character and measures. For stable regular testing one uses the trivial
source character and compatible measures on a quasi-split inner form.
The sum uses the full rational stabilizers, with no discriminant factor.
The definition quantifies over every transversal, with no assertion of
existence or independence of the choice in this statement.

When the source stabilizer measures are aligned for translations by
\(\Delta\), every test \(f\) in this kernel admits a test \(f_0\) there
satisfying \(f_0(cx)=\chi(c)f_0(x)\) for \(c\in\Delta\). **Every** compact
smooth test agreeing with \(f_0\) on \(S\) has the same value under
\(\varepsilon\) as \(f\). This is the step used before extending fibre
values to tests with the prescribed character on the entire auxiliary
torus. The assertion concerns compact tests and algebraic relations. It
does not construct that extension or identify the analytic projection
kernel.
