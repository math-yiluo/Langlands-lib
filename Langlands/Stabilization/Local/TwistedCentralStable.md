# The ordinary compact term on stable auxiliary inputs

The auxiliary construction of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.1.10(3)–(6), pp. 213–216,
applies to the ordinary compact term used in vol. 2, VIII.2.5,
pp. 960–961. `TwistedCentralStableStatement` describes the two
quotients needed before the stable subtraction. It uses the compact
recursion of VIII.1.9, pp. 954–955, and the central transport of
VIII.2.2, pp. 957–958.

For an auxiliary space \(Y\), `auxOrdinary Y` uses the inverse-character
tests and the individual regular orbital forms `Y.S.normalized Y.s`.
They use the quotient measures of the auxiliary action and the
discriminant **downstairs**. The stable forms sum these same forms over
the specified representatives. The identity on tests induces a
surjection from the ordinary quotient to the stable quotient.

Fix the [upper tower](TwistedCentral.md), its laws and a
[presentation by measured points](TwistedGeometric.md). For an upper
Levi point \(p\) write \(\gamma_p\) for the measured generator.
`AuxiliaryCuts` supplies compact tests
\[
 u_p(x)={\bf1}_{H(x)=H(p)}u(x)
\]
on the upper Levi. For a finite family \(c\), the **unweighted**
projection is \(Q(c)(u)=\sum_p c_p\gamma_p([u_p])\).
We say that \(c\) represents \(d\in D_{\rm geom}^{\rm st}(Y)\) if
\(Q(c)(u)=d([u]_{\rm st})\) for all such character tests.

`AuxiliaryCuts.Descent` specifies the following unweighted inputs from
the local geometric distribution and auxiliary transfer theories.

* If \(Q(c)=0\), then \(\sum_p c_p\gamma_p\) belongs to the span of the
  [central relations](TwistedCentralGeom.md). This is the kernel
  assertion of II.1.10(3) in point coordinates. Translation of the
  **point** by \(z\) gives the inverse character in these coordinates.
* For every set \(O\) carrying \(d\) downstairs, some representing family
  gives an upper distribution carried on a set projecting into
  \(\overline O\). This support requirement strengthens the bare lifting
  assertion. The upper distribution may be ordinary.
* At each regular ambient point \(p\), the upper orbital integral of
  \(b(H)u\) is \(a_p b(H(p))\) times the normalized individual auxiliary
  integral of \(u\), for all finite height cutoffs with such a compact
  realization. The nonzero scalar \(a_p\) allows for the quotient measures
  and discriminants in the two normalizations. This comparison concerns
  individual orbits.

Under these hypotheses there is a unique linear map from the stable
geometric distributions of \(Y\) to the dual of the ordinary auxiliary
quotient at level \(g\) satisfying
\[
 J_g(d)([u])=\sum_p c_p A_g(u,p)
\]
for **every** representing family. Here \(A_g\) is the
[central integral of the measured compact row](TwistedCentralSlice.md).
For each ordinary class there is one compact set downstairs such that
the value vanishes whenever \(d\) is carried on a set disjoint from its
twisted conjugacy saturation. Stability in the ambient test after
endoscopic subtraction is a separate assertion.
