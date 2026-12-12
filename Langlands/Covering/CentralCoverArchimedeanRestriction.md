# Restricting a finite central adelic cover to the infinite factor

Let \(G\) be an affine group scheme over a number field \(F\), and let
\(\pi\colon E\to G(\mathbb A_F)\) be a finite central covering.
The map `AdelicGroupPoints.ofInfinite` includes \(G(F_\infty)\) in
\(G(\mathbb A_F)\) with finite coordinate \(1\). Its pullback has carrier
\(\{(x,g)\in E\times G(F_\infty):\pi(x)=\operatorname{ofInfinite}(g)\}\)
with the subgroup topology.

`Langlands.Covering.CentralCover.CoverArchimedeanRestrictionStatement` says that the
second projection of this pullback satisfies `Langlands.RealReductive.IsFiniteCentralCover`.
It is a consequence of base change of covering maps and the finite central kernel condition,
using the pullback group of `CentralCoverPullback` and the product decomposition of
`AdelicGroupProduct`.

The proof `coverArchimedeanRestriction` uses `CoveringFibreProduct.isCoveringMap_projection`
to obtain a local homeomorphism. The surjectivity of \(\pi\) gives a lift of every infinite
point. On the pullback kernel the second coordinate is \(1\), so the first coordinate gives
an injection into \(\ker\pi\). Centrality follows in each coordinate, using centrality in
\(E\) and the identity in \(G(F_\infty)\).
