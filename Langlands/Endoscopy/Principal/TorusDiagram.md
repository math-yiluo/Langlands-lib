# The torus diagram for a principal embedding

This module follows AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3 (`agikms-2410-13504-v3-pdf`),
Appendix E.4–E.5, especially Lemma E.5.2
and the diagram on p. 201. The Lean names `H`, `G`, `S`, `T`, `Tad` in
this module denote **dual** groups. `W` is the Weil group. Each L-group
is a semidirect product with its indicated action.

## Changing the right edge

`IsRatio θ ξ ξ' α` collects the four conclusions of
`Langlands.Endoscopy.EmbeddingVariationStatement`. The continuous central
Weil cocycle satisfies
\[
  \xi'(p)=\alpha(w)\xi(p),\qquad
  \alpha(w)^{-1}\theta(\alpha(w))=z^{-1}w(z)
\]
for \(w\) the projection of \(p\) and a single central \(z\).
`ratio_of_embeddings` specializes `embeddingVariation` to supply this
unique cocycle. It requires equivariance of the pinned twist, embeddings
over \(W\) agreeing on \(\widehat H\), the centralizer equality and
central conjugacies for the two embeddings. For the centralizer input
one can use `Principal.pinnedFixedCentralizer` with
`PinnedFixedCentralizerStatement.of_range_eq` under their fixed-group
and range hypotheses. The equation with \(z\) is invariance of the
cohomology class. It allows values of \(\alpha\) moved by \(\theta\).
`IsRatio.cycle` gives the cycle in \([Z(\widehat G)\to 1]\).

## The other three edges

For one related pair and one choice of χ-data, `TorusDiagram` fixes the
embeddings `sh` and `tg` over \(W\) from \({}^LS\) into \({}^LH\) and
from \({}^LT\) into \({}^LG\), respectively. Its `st` embeds
\(\widehat S\) equivariantly onto the identity component of
\(\widehat T^\theta\). In application it is the dual of the **inverse**
of the admissible \(S\simeq T_\theta\), followed by inclusion. The
identification with that dual and the construction of both horizontal
arrows from the common χ-data are inputs in the application. Here the
properties needed of the arrows are recorded at the level of groups.
`leftEdge` extends `st` by the identity on \(W\).

For \(p=(s,w)\in{}^LS\), `Square ξ η` asserts
\[
  \xi(\mathrm{sh}(p))=\mathrm{tg}\big((\eta(w),1)\,(\mathrm{st}(s),w)\big).
\]
`Square.unique` uses \(p=(1,w)\), injectivity of `tg` and cancellation.
Since `sh` is over \(W\) and `tg` sends the embedded centre to the
centre of \(\widehat G\) by the given inclusion, the ratio passes
through `tg`. Thus `Square.change` constructs the square for \(\xi'\)
with \(\eta'(w)=\mathrm{center}(\alpha(w))\eta(w)\).

## The dual representative

`IsEta` adds to the first square continuity, the Weil cocycle equation,
and equality of the adjoint images of \(\theta\eta(w)\) and \(\eta(w)\).
These are the hypotheses from the initial principal diagram.
`IsEta.cycle` proves that \((\eta^{-1},1)\) is a cycle for
\([\widehat T\xrightarrow{1-\theta}\widehat T_{\rm ad}]\), where the
differential applies the adjoint projection after \(x\mapsto x/\theta(x)\).
The second coordinate is \(1\) for the principal element. The projection
has kernel the embedded centre. Equivariance for both actions therefore
gives `d_center` and `includeCenter`, the map of complexes from
\([Z(\widehat G)\to 1]\). In `IsEta.change`, multiplication by the
central cocycle preserves all the conditions. Finally,
`representative_change` uses uniqueness to give, for *any* second
commuting square,
\[
   (\eta'^{-1},1)=\mathrm{includeCenter}_*(\alpha^{-1},1)\,(\eta^{-1},1).
\]
