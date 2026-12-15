# Variation of L-embeddings by a central cocycle

`Langlands.Endoscopy.embeddingVariation` proves `EmbeddingVariationStatement`
for arbitrary universe levels. This is the group calculation in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Lemma E.5.2, p. 200 (source `agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The centralizer equality of Lemma E.5.1 and the two conjugation identities
are hypotheses.

## Comparison on each fibre

Put \(s_\sigma=(1,\sigma)\) and write \(b_\sigma,b'_\sigma\) for the first
coordinates of its two images. Projection compatibility gives
\[
  \xi'(s_\sigma)=(a_\sigma,1)\xi(s_\sigma),\qquad
  a_\sigma=b'_\sigma b_\sigma^{-1}.
\]
For any \(p\) above \(\sigma\), the element \(s_\sigma^{-1}p\) belongs to
the copy of \(H\). The maps agree there, so multiplying the comparison on
the right by its common image gives \(\xi'(p)=(a_\sigma,1)\xi(p)\).
Conversely, evaluating any such comparison at \(s_\sigma\) and cancelling
\(\xi(s_\sigma)\) proves uniqueness.

Now take \(p=(t,1)s_\sigma\). Expanding by multiplicativity and cancelling
\(\xi(s_\sigma)\) shows that \((a_\sigma,1)\) commutes with \(\xi(t,1)\).
Both right coordinates are trivial. Hence \(a_\sigma\) centralizes every
first coordinate in the given range and belongs to \(Z(G)\) by hypothesis.
Write \(\alpha\) for this centre-valued function.

## Continuity and cocycle identity

The section \(s\) is continuous by `SemidirectProduct.homeomorphProd`,
and `SemidirectProduct.continuous_left` gives continuity of the first
coordinate. Forming the ratio uses the continuous group operations of \(G\).
The subtype topology then gives continuity into the centre. No continuity
of either action is needed.

Expand the comparison at \(s_{\sigma\tau}=s_\sigma s_\tau\) in first
coordinates. The factor \(g(\sigma)(a_\tau)\) commutes with \(b_\sigma\)
because automorphisms preserve centrality (`commute_image_center`).
Cancelling the common right factor \(b_\sigma g(\sigma)(b_\tau)\) gives
\(a_{\sigma\tau}=a_\sigma g(\sigma)(a_\tau)\).

## Fixed class

Choose the central conjugators \(x,y\) for \(\xi,\xi'\), respectively.
In `variation_coboundary` set \(f=g(\sigma)\), \(a=a_\sigma\), \(b=b_\sigma\).
Substitute \(\theta(b)=xb f(x^{-1})\) into
\(\theta(a)\theta(b)=yab f(y^{-1})\). Moving central factors past \(b\)
and cancelling it yields
\[
  \theta(a)x f(x^{-1})=ay f(y^{-1}).
\]
Reordering the central factors gives
\(a^{-1}\theta(a)=(xy^{-1})^{-1} f(xy^{-1})\).
Thus the single element \(z=xy^{-1}\) witnesses the coboundary identity
for every \(\sigma\). The calculation uses the conjugation identities
directly. Commutation of \(\theta\) with the action gives the interpretation
as invariance of the cohomology class.
