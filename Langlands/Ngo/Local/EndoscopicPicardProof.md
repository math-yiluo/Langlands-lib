# Comparing the two cameral Picard dimensions

`endoscopicPicard` proves [EndoscopicPicardStatement](EndoscopicPicard.md),
the split geometric form of Ngô, *Le lemme fondamental pour les algèbres
de Lie*, (3.11.1) and Lemma 3.11.2, p. 54. For the map
\(\mu\colon J_a\to J_{H,a_H}\) given by `endoscopicTransfer`, the result is

\[
1\longrightarrow R\longrightarrow P(J_a)\longrightarrow P(J_{H,a_H})
  \longrightarrow 1,\qquad
\dim R=\operatorname{length}_{K[[t]]}\operatorname{coker}(\operatorname{Lie}\mu)=r,
\]

where \(r\) is the order along \(a_H\) of the complementary root half-product.

## The common conductor

The ambient discriminant is nonzero on the generic point. By
`transferArc_nonzero` the endoscopic discriminant is nonzero there as well.
Apply [`cameralPicard`](CameralPicardProof.md) via `CameralPicardStatement.of_root`
to both arcs. This proves smoothness and affineness on the disc and gives
presentations of the Picard functors of dimensions \(\delta_G,\delta_H\).
A geometric cameral lift of \(a_H\) is also a lift of \(a\). At this lift
`cameralConductor_transfer` identifies the conductors. Writing \(c\) for
their common value and \(d_G,d_H\) for the discriminant orders, the two
comparisons and `discriminantOrder_transfer` give

\[
2\delta_G+c=d_G=d_H+2r=2\delta_H+c+2r.
\]

Thus \(\delta_G=\delta_H+r\). This uses Proposition 3.7.5 (p. 47) and
§1.10.3 (p. 21). The last display in the proof of Lemma 3.11.2 on p. 54
omits the factor \(1/2\) multiplying the difference of discriminant orders.

## The common integral model

Use the normalized endoscopic model \(Z\) from the second comparison.
`isIso_endoscopicTransfer` with `cameralTransferRegular` shows that \(\mu\)
is a generic isomorphism. The normalized cameral comparison gives a second
generic isomorphism \(J_{H,a_H}\to Z\). The valuation description shows
that the Picard presentation for \(Z\) by finite type stages has dimension
zero. Hence [`lieColength_of_dim`](../../GroupScheme/Loop/ModelDimension.md)
computes the Lie colength of \(\mu\) by comparing both models with \(Z\).

With these same three presentations, `localRepresentative` and `picardKernel`,
[`hasPicardSequence_of_dim`](../../GroupScheme/Loop/PicardSequence.md)
identifies the affine kernel of finite type and gives exactness with
faithfully flat local lifts. Over any algebraically closed extension \(L/K\)
the Picard map is surjective, and the boundary identifies \(R(L)\) with
\(J_{H,a_H}(L[[t]])/\mu(J_a(L[[t]]))\).
