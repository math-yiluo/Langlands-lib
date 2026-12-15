# Central variation of two maps over the Weil group

`Langlands.Endoscopy.EmbeddingVariationStatement` isolates the topological
group calculation of Lemma E.5.2 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Appendix E, p. 200. Source `agikms-2410-13504-v3`,
file `Atobe-Gan-Ichino-Kaletha-Minguez-Shin--Local intertwining relations and co-tempered A-packets--2024.pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

## Statement

Here \(H,G\) stand for the two **dual** groups, and \(W\) for the Weil
group. The actions \(h,g\) of \(W\) need not agree on the copy of \(H\).
The automorphism \(\theta\) of \(G\) commutes with the action \(g\). Use the
product topology of `SemidirectProduct.productTopology` on both semidirect
products. Suppose that continuous homomorphisms
\(\xi,\xi' : H\rtimes_h W\to G\rtimes_g W\) preserve the projection to
\(W\) and agree on \(H\). Assume that

* the centralizer in \(G\) of the common image of \(H\) is \(Z(G)\), as in E.5.1, and
* for each of the two maps \(\zeta\), there is a single \(x\in Z(G)\) such
  that applying \(\theta\) to the first coordinate of \(\zeta\) gives
  conjugation of \(\zeta\) by \((x,1)\). The element can depend on the map.

Then there is a unique continuous central cocycle \(\alpha\) such that
\(\xi'(t,\sigma)=(\alpha(\sigma),1)\xi(t,\sigma)\) and its class is fixed
by \(\theta\). The conclusion spells out both conditions on the cocycle
in \(G\), with \(z\) central and independent of \(\sigma\),
\[
 \alpha(\sigma\tau)=\alpha(\sigma)g(\sigma)(\alpha(\tau)),\qquad
 \alpha(\sigma)^{-1}\theta(\alpha(\sigma))=z^{-1}g(\sigma)(z).
\]
Only \(\alpha\) is asserted unique. Indeed, evaluating the comparison at
\((1,\sigma)\) forces the first-coordinate ratio in the order \(\xi'\xi^{-1}\).
If \(x,y\) implement the two conjugations respectively, the coboundary
convention gives \(z=xy^{-1}\).

## Scope

This is a derived statement. It retains the centralizer and conjugation
inputs of the source proof and allows arbitrary groups satisfying them.
The topologies on \(H,W\) are arbitrary and only \(G\) needs topological
group operations for continuity of the ratio. No algebraicity or injectivity
of the two maps is needed for the comparison. There is no assertion that
every central cocycle with fixed class gives an allowed endoscopic datum.
The module states the implication. Applying it to Proposition E.4.1
(pp. 199–202) additionally requires the principal datum, the centralizer
calculation, verification of both conjugation identities, and comparison of
packets, Whittaker extensions and transfer factors.
