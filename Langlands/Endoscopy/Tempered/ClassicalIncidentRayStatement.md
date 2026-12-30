# The coefficient on a classical Kostant ray

`Langlands.Endoscopy.Tempered.ClassicalIncidentRayStatement` combines
three ingredients. In [AGIKMS](https://arxiv.org/abs/2410.13504v3),
Appendix D.3–D.4, pp. 185–189, Lemma D.3.1 compares splittings at a
related pair and D.4 separates the regular coefficients. Appendix D.5,
pp. 189–195, gives the Fourier factor. Here the Library uses a Kostant
section and a rational lift modulo the center to evaluate the first
Lie transfer factor. This step uses `KostantCoverIncidentStatement`
and `KostantCoverFactorStatement`, the latter derived from Kottwitz,
*Transfer factors for Lie algebras*, Theorem 5.1 and §§5.5–5.9,
pp. 136–137. The regular slice coefficients retain the changes of
centralizer measure.

Work over a \(p\)-adic field with additive character \(\psi\) and
self-dual Haar measure \(\tau\). Use the kernel pairings \(P,Q\),
linear isometries to a `ClassicalTriple` and three `TorusAction`
hypotheses of `ClassicalRayComparisonStatement`. Write \(\varepsilon\)
for the source `spectralTate` divided by the product of the two target
values. There are `WeilData` for the pairings satisfying `Kottwitz`,
with \((\Delta_w,\Delta_s,\Delta_{\rm opp})=(\varepsilon,1,1)\).
The torus epsilon functions at \(\psi\) give this numerator and
denominator, \(\varepsilon_S=\varepsilon_{T'}\), \(Q=q\), \(Q'=q'\),
and `OppositeIsotropic` holds for \(Q'\). The ratio of the kernel
Weil indices times \(\varepsilon\) is one.

Take the normed algebraic closure with continuous structure map,
ordinary context, group factors, Whittaker normalization with this
\(\varepsilon\), and near-zero comparison on exponentials as in
`ClassicalRayComparisonStatement`. Require `P.IsKernel`, connected
reductive target, `OrdinaryGeometry` and `OrdinaryComparison` for the
homogeneous Lie data \(E\). Fix an ordinary row with target \(y\),
source points \(x_j\), and a matching point \(x\) with auxiliary
diagram \(D_0\) satisfying \(D_0.z=x\). Use a principal expansion
of the pinning on the simply connected cover with the specified
integer root-vector rescaling. Assume \(Y\) on that cover is rational,
has the prescribed geometric Kostant value for a regular Cartan
element and satisfies \(Z_G(x-fY)=G\), where \(f\) is the differential
of the map to \(G\).

The first transfer factor for this diagram equals one. There is a
rational \(Y_0\) realizing the opposite principal vector. Fix a unit
\(s\) of the field with \(s^{2n}\to0\), source regularity, a character
germ \(U\), an orbit label \(a_0\), representatives \(N\) and a map
\(J\) from labels to row indices. Suppose \(N(a_0)\) is rationally
conjugate to \(fY_0\), and only \(j=J(a_0)\) can have \(N(a_0)\)
in the closure of the scaled conjugates of \(x_j\).

Let \(m_j\) be nonzero complex numbers and \(d_j\) the Lie
discriminant factors of \(x_j\). For every vector \(v\), assume the
source row with weights \(d_jm_jv_j\) has `RegularSlices` for \(U,s\)
with coefficients \(v_{J(a)}\). Put
\[
 \Lambda(a)=\frac{E.\Delta(y,x_{J(a)})}{m_{J(a)}}m_{J(a_0)}.
\]
Then \(x_{J(a_0)}\) is rationally conjugate to \(x\). The original
source row has coefficients \(\Lambda(a)/m_{J(a_0)}\), and
\[
 \Lambda(a_0)=E.\Delta(y,x)=\varepsilon
   =\operatorname{normalizedNilpotentFactor}(\Delta_w,\Delta_{\rm opp},1),
 \qquad \frac{P.\mathrm{gamma}}{Q.\mathrm{gamma}}\Lambda(a_0)=1.
\]
The masses may vary across the row.
