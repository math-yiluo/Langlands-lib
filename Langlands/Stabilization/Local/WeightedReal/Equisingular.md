# The real equisingular weighted integral

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.2, pp. 185–186, give the first case of the definition of
\(J^{\tilde G}_{\tilde M}(\gamma,\omega,f)\). See also V.1.3, p. 474.
For the hull description of the weight see Arthur, *The local behaviour of
weighted orbital integrals*, p. 224. `equisingularJ` writes the quotient
formula over \(\mathbb R\) using `ManifoldTestFunction` in left coordinates.

## Centralizers and coordinates

`LeviChart.ofLeviSpace` uses an `MW.LeviSpace` with the finite geometric
outer order hypotheses. `LeviChart` records the data used in the integral,
including a morphism \(j:M\to G\) and origin \(z\). With twists \(\tau,\theta\)
the equality \(j\tau=\operatorname{Int}(z)\theta j\) makes the map
\(p\mapsto j(p)z\) intertwine twisted conjugation, as `point_conj` proves.

`RealCentralizer` represents the entire fixed subgroup scheme for
\(\operatorname{Int}(p)\tau\), also for a nonsemisimple \(p\).
`Equisingular` expresses \(M_\gamma=G_\gamma\) by an isomorphism of the
algebraic identity components compatible with \(j\). The subgroup \(H\) used
for integration is the image under \(j\) of the **real points of the algebraic
identity component** of the Levi centralizer. `stabilizer_le` uses the fixed
subgroup description and `point_conj` to prove that this subgroup centralizes
\(j(p)z\) in the twisted sense.

## Height data and weight

`RealParabolic` represents a rational parabolic with the specified Levi and
an origin-stable unipotent radical. `RealParabolicHeights` supplies Euclidean
root and Levi coordinates, a covering family of these parabolics indexed by
`parabolics R a`, a maximal compact subgroup \(K\), and factorizations
\(g=j(m)nk\). The projected height for **every** such factorization is the
specified surjective linear projection of
\(\chi\mapsto\log|\chi(m)|\). This projection depends only on values on
\(\tau\)-invariant characters. The data impose the positive orthogonal set
condition on the negative projected heights for adjacent chambers.
These are input coordinates. The definition does not construct the Iwasawa
systems, identify the root realization from the group, or fix a scale for
the relative Haar measure.

`volume_mul` proves that replacing \(g\) by \(j(m)g\) translates every vertex
by the negative projected logarithmic height of \(m\). Indeed one can use
the same radical and compact factors, then apply `logHeight_mul`. Translation
invariance of `arthurWeight` gives the descent `orbitWeight` to \(H\backslash G(\mathbb R)\).

## Normalization

Put \(x=j(p)z\), and let \(A_s\) be the semisimple part of the differential
of \(\operatorname{Int}(x)\theta\). `realDiscriminantRoot` uses
\(D^{1/2}=|\det(1-A_s\mid\mathfrak g/\ker(1-A_s))|^{1/2}\).
For \(\omega|_H=1\), the value is
\[
D^{1/2}\int_{H\backslash G(\mathbb R)}
 \omega(g) f(g^{-1}x\theta(g))
 \operatorname{vol}_{dV}\bigl(\operatorname{conv}\{-H_P(g)\}_P\bigr)\,d\nu(Hg).
\]
`OrbitMeasure` imposes the quotient integration formula with ambient measure
`dg` and denominator measure `m.dh` on \(H\). There is no component index.
If \(\omega|_H\ne 1\), `weightedOrbit` makes the density zero. Cancellation
for a character trivial on \(H\) but nontrivial on the full centralizer is
a further assertion. Absolute convergence and identification with a spectral
limit are separate from this definition of the integral.
