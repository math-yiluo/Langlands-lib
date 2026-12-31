# Common central projection at the local bases

Fix a local Lie family \(U\) for a Levi \(M\) over a nonarchimedean
local field \(F\), a simply connected derived cover with projection
\(\pi\), and a Galois pinning of the cover over \(K\). Write
\(\Omega=F^{\mathrm{sep}}\) and fix an \(F\)-isomorphism
\(\phi:\Omega\to K\).

`LocalLieFamily.CoverAlignment` requires a point \(m\) of the cover
over \(K\) and a `CorrectionMap` to the Kostant root maps of \(U\).
On points, after identifying coefficient fields, this map is conjugation
by \(m\) followed by \(\pi\). The root bijection \(e\) must intertwine
the two pinned Galois actions, and \(\pi(m\,\sigma(m)^{-1})\) must be
central for each \(\sigma\). These conditions are independent of the
regular parameter.

Given an alignment and a `CoverCorrection` at a parameter, write \(g\)
for its lifted diagonalizer transported to \(K\), and \(z\) for its
regular Cartan point. Set \(h=g^{-1}m\) and
\(A_i=\phi(z.\mathrm{value}(e(i)))\). The lemma `CoverAlignment.neg`
gives the sign law by linearity of the toral coordinates.
`CoverAlignment.products` gives Weyl elements \(w_\sigma\) satisfying
the twisted Galois law for \(A\), with
\[
  \pi\bigl(h\,\mathrm{factor}(n,A,w_\sigma)\,\sigma(h)^{-1}\bigr)
     = \pi\bigl(m\,\sigma(m)^{-1}\bigr)
\]
for every canonical Tits section \(n\).

Indeed, apply `CorrectionMap.corrected` to the model Weyl element for
\(\phi^{-1}\sigma\phi\). Intertwining the root permutations gives the
Galois law from the corresponding identity on \(z\). Transporting the
correction along \(\phi\) identifies the projection of the factor
conjugated by \(m\) with \(\pi(g\,\sigma(g)^{-1})\). Substitution leaves
the projected coboundary of \(m\) conjugated by \(\pi(\sigma(g))^{-1}\).
Centrality removes that conjugation.
