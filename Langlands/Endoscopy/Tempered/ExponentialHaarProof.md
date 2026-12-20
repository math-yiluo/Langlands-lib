# Local Haar comparison by counting cosets

`Langlands.Endoscopy.Tempered.exponentialLeftHaar` compares an additive
Haar measure \(\nu\) on the chart domain space \(Y\) with a left Haar
measure \(\mu\) on \(G\). It uses the chart and compact open additive
subgroup \(L\) of `ExponentialHaarStatement` and requires no right
invariance. Write \(v_\nu\) and \(v_\mu\) for the real volumes given by
`Measure.real`.

Apply `exponentialFactor` with the zero projection. This gives a
neighborhood \(V\) of zero in the chart source such that for \(x\in V\)
and every \(B=tL\subseteq V\) with \(t\ne 0\),
\[
 e(x+B)=e(x)e(B).
\]
Such copies of \(L\) fit inside any neighborhood of zero. Indeed, the
tube lemma for scalar multiplication on \(\{0\}\times L\) gives a
neighborhood of scalars sending all of \(L\) into the prescribed set.
The field has arbitrarily small nonzero scalars, and multiplication by
one of them preserves compactness and openness.

Fix a reference copy \(M\subseteq V\). For a compact open
\(U\subseteq V\), the tube lemma applied to addition on
\(U\times\{0\}\) gives a neighborhood \(W\) of zero with
\(U+W\subseteq U\). Choose \(B=tL\subseteq W\cap M\). Both \(U\) and
\(M\) are unions of cosets of this same subgroup \(B\).

For \(T=U\) or \(T=M\), the image of \(T\) in \(Y/B\) is finite because
\(T\) is compact and the quotient map is locally constant. Its fibers
in \(T\) are full cosets. The chart is injective there, so their images
are disjoint left translates of \(e(B)\). Summing the volumes on each
side over the same finite index set gives
\[
 v_\mu(e(T))\,v_\nu(B)=v_\nu(T)\,v_\mu(e(B)).
\]
The nonempty compact open sets \(M,e(M),B\) have positive finite
volumes. Use the identity for \(M\) to eliminate \(v_\mu(e(B))\) from
the one for \(U\), and cancel \(v_\nu(B)\). Thus the single scale
\[
 c=\frac{v_\nu(M)}{v_\mu(e(M))}>0
\]
satisfies \(v_{c\mu}(e(U))=v_\nu(U)\) for every such \(U\), including
the empty set.

`Langlands.Endoscopy.Tempered.exponentialHaar` proves
`ExponentialHaarStatement` by adding right invariance. For any
\(a\in G\), the set \(a e(U)a^{-1}\) is the preimage of \(a e(U)\)
under right multiplication by \(a\). Right invariance and then left
invariance give it the same measure as \(e(U)\), so the same \(c\) and
\(V\) work for every conjugation.
