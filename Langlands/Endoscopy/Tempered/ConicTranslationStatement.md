# Fourier tests with nontrivial right translations

`Langlands.Endoscopy.Tempered.ConicTranslationStatement` combines Fourier
inversion on lattice tests with `ConicSeparationStatement` and `MixedChart`.
This is a step toward `ConicVanishing` for character expansions as used in
AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, Appendix D.4, pp. 188–189.

Use the finite-dimensional space \(Y\) over a nonarchimedean local field
\(F\) with the module topology, Borel structure, additive Haar measure
\(dY\), nontrivial unitary additive character \(\psi\) and symmetric
nondegenerate form \(\beta\). Write \(T\) for the Fourier transform with
kernel \(E(y,x)=\psi(\beta(y,x))\). A group \(G\) with a Hausdorff topology
acts by continuous linear maps preserving the pairing and a continuous map
\(\chi\) to a Hausdorff space. Assume an open partial homeomorphism
\(e:Y\to G\) satisfying `MixedChart F e` and equivariance
\(e(g y)=g e(y)g^{-1}\) when both coordinates lie in its source.

Fix \(p,a_n\in F^\times\) with \(p^h\to0\) and \(a_n\to0\), a compact
set \(C\) disjoint from the fiber of \(\chi(0)\), and compact open additive
subgroups \(M,W\) of \(Y\) with \(W\) inside the source of \(e\).
For all sufficiently large \(n\), uniformly for \(h\ge0\) and \(x\)
satisfying \(p^h(x+M)\subset C\), there exist Schwartz–Bruhat tests
\(\phi\) on \(Y\) and \(b\) on \(G\) such that

* `InChart e φ b` holds, so both supports lie in their respective chart
  domains and \(b(e(y))=\phi(y)\) there.
* For some \(c\in\mathbb C^\times\),
  \(T\phi(y)=c\,1_{x+M}(a_n y)\).
* For each \(g\in G\), some \(w\in W\) and \(r\in\mathbb C\) with \(r\ne1\)
  satisfy \(b(jg e(w)g^{-1})=r b(j)\) for every \(j\in G\).

The last condition allows the translating element to depend on \(g\).
