# Conic vanishing for an irreducible character

`Langlands.Endoscopy.Tempered.ConicCharacterStatement` supplies the
`ConicVanishing` hypothesis in `ShellDescentStatement` for a local Fourier
extension of an irreducible admissible character. This is an auxiliary
result toward the character expansion used in AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, Appendix D.4,
pp. 188–189. It follows from `ConicTranslationStatement` and the spanning
property of a nonzero orbit in an irreducible representation.

Use a finite-dimensional space \(Y\) over a nonarchimedean local field \(F\)
with the module topology, Borel structure and additive Haar measure. Fix
a nontrivial unitary additive character and a nondegenerate symmetric
bilinear form on \(Y\), and let \(T\) be their Fourier operator. Let \(G\)
be a locally compact totally disconnected Hausdorff group equipped with a
two-sided Haar measure \(\mu\) on its Borel sets. It acts by continuous
linear maps preserving the bilinear form and a continuous map \(\chi\)
into a Hausdorff space. Use an open partial homeomorphism \(e:Y\to G\)
satisfying `MixedChart F e` and \(e(g y)=g e(y)g^{-1}\) whenever both
coordinates belong to its source.

Take an irreducible admissible complex representation \(\pi\) and any
distribution \(Q\) on \(Y\) such that
\[
 \operatorname{tr}\pi_\mu(b)=Q(T\phi)
\]
for every pair of Schwartz–Bruhat tests related by `InChart e φ b`.
For units \(p,a_n\) with \(p^h\to0\), \(a_n\to0\), set
\(R_n(f)=Q(y\mapsto f(a_n y))\). Then for every compact \(C\)
disjoint from \(\chi^{-1}\{\chi(0)\}\) and every compact open additive
subgroup \(M\), all sufficiently large \(n\) satisfy
\[
 R_n(1_{x+M})=0
 \quad\text{whenever } h\ge0,\quad p^h(x+M)\subset C.
\]
In particular the threshold is uniform in \(x,h\).
