# Positioning the levels and correcting their transporters

`Langlands.Stabilization.mwGoodPosition` proves
[`MWGoodPositionStatement`](MWGoodPosition.md). The argument works at
one finite place \(v\) of \(W\setminus V\) at a time. Write \(k=F_v\),
let \(i:A\to G\) be the given split subtorus, and use the equality of
triplets to regard both levels \(K,K'\) as subgroups of \(G(k)\).

## Positioning one level

The level data give a pinned hyperspecial model \(M\) with integral points
\(K\). Its reductivity gives a connected reductive special fibre. By
`IntegralModel.exists_maximalSplitTorus_of_reductive_localField`, there is
a closed split torus \(S\) in \(M\) which is maximal split on both fibres.
Write \(j_k:S_k\to G\) for its generic embedding.

By `exists_maximalSplitTorus_extension`, write \(i=t\circ a\) with
\(t:T\to G\) maximal split. The first part of `maximalSplitTorusConjugacy`
gives \(g\in G(k)\) and an isomorphism \(e:S_k\to T\) such that
\[
  \operatorname{Int}(g)\circ j_k=t\circ e.
\]
In `GoodPosition.move` we compose the generic identification of \(M\)
with \(\operatorname{Int}(g)\). The integral group, the torus \(S\) and the
special fibre stay the same. The new generic embedding is maximal split
and \(i\) factors through it via \(e^{-1}\circ a\). By
`IntegralModel.transport_integralPoints`, the new integral points are
\(gKg^{-1}\). This proves `Positioned i K g`. Apply `moveLevel` separately
to each level and choose the two families of positioning elements.

## Correcting arbitrary positioning elements

Now take **any** \(g,h\) positioning \(K,K'\), respectively. Write
\(p:G\to G_{\mathrm{ad}}\) for the adjoint quotient. Suppose the action of
\(m\in G_{\mathrm{ad}}(k)\) takes \(K\) onto \(K'\). Since \(p(g)\) acts by
conjugation by \(g\), the element
\[
  x=p(h)m p(g)^{-1}
\]
takes \(gKg^{-1}\) onto \(hK'h^{-1}\). In `GoodPosition.correct` we apply
`HyperspecialAdjointPositionStatement` to the two witnessing models and
\(x\). This gives another transporter \(y\) between the positioned groups
which acts identically on \(i(A)\) on points over every \(k\)-scheme.

Return to the original coordinates and set
\[
  r=p(h)^{-1}yp(g),\qquad c=m^{-1}r.
\]
Since \(r\) takes \(K\) onto \(K'\), \(c\) stabilizes \(K\). Thus \(mc=r\)
still carries \(K\) onto \(K'\), while the element acting trivially on the
torus in the chosen coordinates is \(p(h)mc\,p(g)^{-1}=y\).

## Pulling back the unit

Choose the corrections place by place. For `ambientUnits` the transporter
is \(mc\), and `openLevel` supplies openness of the original target \(K'\)
from its level data. In the Borel Haar coordinates \(dg\) of `UnitPlace`,
`GoodPosition.units` applies `HyperspecialUnitStatement` with the assumed
`HarmonicAnalysis.AdjointInnerHaarStatement` and takes its pointwise
conclusion. For every \(z\in G(k)\),
\[
 u_{K'}(\operatorname{Ad}(mc)z)=u_K(z),\qquad
 u_L=\frac{\mathbf 1_L}{dg(L)}.
\]
This comparison uses the original levels and requires no change of
variables for weighted orbital integrals.
