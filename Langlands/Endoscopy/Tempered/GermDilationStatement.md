# Square dilations in the local character expansion

This is the homogeneity step of Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, Appendix D.3, pp. 183–185, and D.4, pp. 188–189. It derives the
single-group input `Expands` of `RegularCoefficientStatement` from a germ
identity and square homogeneity. Both the local character expansion and
homogeneity are hypotheses. No transfer assertion is part of this step.

## Germ and chart

Let \(Y\) be a finite-dimensional space over a nonarchimedean local field
\(F\) with its module topology and Borel sets. Fix a nontrivial continuous
unitary additive character \(\psi\), nondegenerate symmetric bilinear form
\(\beta\) and additive Haar measure \(dY\). The transform is
\(T\varphi(y)=\int\psi(\beta(y,z))\varphi(z)\,dY(z)\).
Let \(G\) be a locally profinite group with Borel Haar measure \(\mu\).
Use a local homeomorphism \(e\) from an open neighborhood of zero in \(Y\)
onto an open neighborhood of the identity in \(G\), with \(e(0)=1\).
The application uses an exponential chart. `InChart e φ b` says that the two
Schwartz–Bruhat tests have support in the source and target respectively,
and that \(b(e(y))=\varphi(y)\) on the source.

Take an indexed family \(\pi_a\) of irreducible admissible representations.
`CharacterGerm` records two finite families of distributions \(D_r,E_j\) on
\(Y\), coefficients \(c_{ar},b_{aj}\), a common natural number \(d\) for
the regular terms and smaller natural numbers \(d_j<d\) for the other terms.
For each \(a\) assume the following formula holds for all tests in the chart
with \(\varphi\) supported in a sufficiently small neighborhood of zero,
\[
 \Theta_{\pi_a,\mu}(b)=\sum_r c_{ar}D_r(T\varphi)+\sum_j b_{aj}E_j(T\varphi).
\]
The neighborhood may depend on \(a\). The identity includes all measure
normalizations required for these coefficients.

## From a germ to contracting charts

Let \(q(t)\) be the additive Haar modulus of multiplication by
\(t\in F^\times\), viewed in \(\mathbb C\) by `dilationRadius`. Write
\(\varphi_s(y)=\varphi(s^{-1}y)\). `SquareHomogeneous F D m` means
\(D(\varphi_{t^2})=q(t)^m D(\varphi)\) for every unit of the field and
every test. Assume this property for \(D_r\) with exponent \(d\) and for
\(E_j\) with exponent \(d_j\). The exponents in the application are orbit
dimensions. The `regularDilation` test for \(N=\dim_F Y\) is
\[
  R_t\varphi=\frac{q(t)^d}{q(t)^{2N}}\varphi_{t^2}.
\]

For any sequence \(t_n\in F^\times\) tending to zero in \(F\),
`GermDilationStatement` asserts the existence of group tests \(C_n\varphi\)
which eventually correspond in the chart to \(R_{t_n}\varphi\) for each
\(\varphi\). Their supports eventually lie in every neighborhood of the
identity. `CharacterGerm.onCharts` uses \(C_n\), \(T\), \(q(t_n)\), and
gaps \(d-d_j\) in the `Expansion` of the same distributions and coefficients.
It satisfies `Expands`, so the radii tend to zero, the gaps are positive,
and for each \(a,\varphi\) eventually
\[
 \Theta_{\pi_a,\mu}(C_n\varphi)=\sum_r c_{ar}D_r(T\varphi)
       +\sum_j q(t_n)^{d-d_j} b_{aj} E_j(T\varphi).
\]
This conclusion only uses the behavior for large \(n\). It permits arbitrary
values of the transported tests before they fit inside the chart.
