# Complex-place normalization with a varying right argument

`KPComplexPlaceRightJetNormalizationStatement` concerns a complex place \(v\)
of a number field and a continuous homomorphic lift \(s\) of the insertion
of \(\mathrm{GL}_r(\mathbb C)\) into the adelic group. The covering
coefficient group is killed by \(n\), the inducing character \(\omega\) is
continuous, and \(\chi\) is its root-power Hecke character for adjacent
indices \(j=i+1\). The statement supplies diagonal weights \(k\) and a
polar presentation \(d\) of \(\chi_v\) with weight \(n(k_i-k_j)\).
Write \(u(\nu)=d.\mathrm{exponent}/n+\nu_i-\nu_j\).

Fix compact supports \(K_a\subset\mathbb R^2\) and \(K_x\subset X\) in
the angle variables and a real normed space \(X\), respectively.
For orders \(q_a>2\) and \(q_x\geq 0\), \(B(u)\) is a bounded linear
operator from nested test jets supported in those compacts to the
order-\(q_x\) test jets supported in \(K_x\). It is holomorphic in
operator norm on \(\operatorname{Re}u>-1\).

Let \(F\) be archimedean smooth with the \(\nu\)-twisted Borel induced law
for \(\omega\). On the angle rectangle
\([0,\pi/2]\times[-\pi,\pi]\), the input jet represents
\((-1)^{k_i}e^{\mathrm{i}(k_j-k_i)a_2}\eta(y)F(s(b(a))g(y))\).
Here \(b(a)\) is the embedded unitary block `complexDiskAngleCompact`,
\(g\) is a right-argument map, and \(\eta\) is a scalar cutoff. In the
region \(\operatorname{Re}u(\nu)>0\), the output evaluated at \(y\)
equals the simple-place integral at \(g(y)\), multiplied by
\(\eta(y)\) and the reciprocal Tate factor for \(\chi_v\) at
\(n(\nu_i-\nu_j)\). This reciprocal is
\(\Gamma_{\mathbb C}(n u(\nu)+|d.\mathrm{weight}|/2)^{-1}\).
The integral uses
`kpComplexCoordinateMeasure`, whose simple-root coordinate has twice
Euclidean area.

The proof removes the height twist from \(F\) to apply
`kpComplexPlaceFlatRestriction`. It factors each right point into the
lift of its complex component and a point with trivial complex
component, then right-translates the local section and restores the
height. `kpComplexPlaceRootWeights` identifies the reciprocal Tate
factor with the reciprocal gamma factor of the split jet operator.
The unique inversion coordinate identifies the two integrals and
introduces the factor of two for the area convention. This gives an
operator-norm form of the simple complex pole-clearing calculation in
Kazhdan and Patterson, *Metaplectic forms* (1984), §I.6, pp. 101–102,
Proposition I.6.1 and the measure remark after Lemma I.6.2. With the
same gamma argument and integral kernel, Tate's reciprocal factor and
the trace measure give \(\pi\) times the paper's normalized integral.
