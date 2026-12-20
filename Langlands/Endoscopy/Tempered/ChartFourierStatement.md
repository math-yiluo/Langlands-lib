# Fourier transforms in an equivariant chart

`Langlands.Endoscopy.Tempered.ChartFourierStatement` describes the invariance
available from a character in a neighborhood of the identity. It is a
derived step toward the local expansion used in AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, Appendix D.4,
pp. 188–189. The argument uses Fourier inversion on Schwartz–Bruhat tests
and compactness. It applies to any conjugation invariant distribution.

Let \(Y\) be a finite-dimensional topological vector space over a
nonarchimedean local field \(F\), with the module topology and Borel
measurable space. Fix a nontrivial unitary additive character \(\psi\), a
nondegenerate symmetric bilinear form \(\beta\) and an additive Haar measure
\(dY\). Write
\[
  T\varphi(y)=\int_Y\psi(\beta(y,x))\varphi(x)\,dY(x).
\]
Let a Hausdorff topological group \(G\) act continuously on \(Y\), commuting
with scalars and preserving the form and the measure. Suppose \(e\) is a
homeomorphism between open subsets of \(Y\) and \(G\), with zero in its
source, such that \(e(gy)=g e(y)g^{-1}\) whenever both arguments are in
the source.

For every conjugation invariant distribution \(\Theta\) on \(G\), there is a
distribution \(Q\) on \(Y\) such that \(\Theta(b)=Q(T\varphi)\) for each
pair `InChart e φ b`. This means that the two tests are supported in the
source and target respectively and \(b(e(y))=\varphi(y)\) on the source.

For **every** sequence \(t_n\in F^\times\) tending to zero, put
\(R_n(f)=Q(y\mapsto f(t_n y))\). For fixed \(g\) and \(f\), the equality
\[
  R_n(y\mapsto f(gy))=R_n(f)
\]
holds for all sufficiently large \(n\). Given any compact \(K\subset G\)
and compact open additive subgroup \(L\subset Y\), one threshold works for
all \(g\in K\) and all tests invariant under translation by \(L\). These
tests can have arbitrarily large support since their Fourier transforms
are all supported in the same compact annihilator of \(L\).
