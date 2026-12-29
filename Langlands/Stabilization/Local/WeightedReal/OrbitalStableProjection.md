# Kernel and stable image on compact orbital tests

`OrbitalStableProjectionStatement` treats the orbital case of the central
projection in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1 (2016), II.1.10 (4)–(5), pp. 214–215, and the argument for
V.2.1 (6), pp. 496–497.

Use a geometrically inner chart, the derived inclusion and
`RealAdjointFiberStatement` for each twist and characteristic polynomial
on the derived group. Assume `Transfer.Archimedean.OrbitalStatement` for
regular orbital integrals and absolute convergence on all neutral orbital
data. Let \(M=\) `realOrbital` in the continuous dual of the regular
quotient. For a locally compact subgroup \(C\) of the real centre assume
`CompactCentralTransport` modulo the derived group. Fix a continuous
character \(\chi=\lambda_\natural^{-1}\) in MW's convention. Use a right
invariant Borel measure \(\nu\) on \(C\), finite on compact sets and positive
on nonempty opens. With the chosen Haar measure in the application, put
\[
 f_c(x)=f(cx),\qquad L(c)\delta(f)=\delta(f_c),\qquad
 P\delta(f)=\int_C \chi(c)^{-1}\delta(f_c)\,d\nu(c),
\]
where evaluation of a form on a compact smooth test means evaluation after
projection to the regular quotient. Write \(R_M\) for the span of
\(L(c)\delta-\chi(c)\delta\) for \(\delta\in M\).

* On \(M\), the kernel of \(P\) is exactly \(R_M\).
* Let \(K=\) `regularSumKernel`. If \(P\delta\) vanishes on \(K\), then
  \(\delta\in M\) has a representative \(\varepsilon\in M\) modulo \(R_M\)
  vanishing on \(K\). The converse holds when the source stabilizer
  measures are aligned for every translation by \(C\).

Here \(K\) tests vanishing of the unscaled regular sums for every transversal
of rational classes in a geometric class. For the stable interpretation use
quasi-split inner data with trivial source character and compatible measures.
The pairing uses compact tests throughout. The statement does not address
tests compact modulo the centre, arbitrary transverse derivatives or the
induction for transferred orbital forms.

The lifting argument uses a representative supported on finitely many
derived cosets distinct modulo \(C\), transforming by \(\chi\) on the
central intersection with the derived group. Smooth fibre weights preserve
\(K\) and separate the central translates modulo the derived group. Testing
against these weights detects each component by `FibreDetectionStatement`.
