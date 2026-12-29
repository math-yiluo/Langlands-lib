# Central representatives on affine tests of a line twist

`Langlands.Ngo.Hitchin.lineArcCentreProof` proves
[`LineArcCentreStatement`](LineArcCentre.md). It applies `lineArcCentre`
with the three premises `CentralFrameEvaluationStatement`,
`Local.TwistedArcCentreStatement` and `Local.GeometricArcCentreStatement`.
The ring $R$ of the arc is an arbitrary commutative ring with the specified
$F$-point and retraction $\ell$ over $k$.

The [line frame](LineGroupIso.md) identifies the group on the arc with
the pullback of the centralizer at the base coordinate in that frame.
[Evaluation before the line twist](../Local/RestrictCentre.md) supplies
one family of sections indexed by homomorphisms
$\psi\colon L.X/Q(L)\to F^\times$. The [transport argument](LineCentre.md)
carries this family back to the group on the arc and shows that its
reductions meet all rational components of the specified fibre.

Unfolding `LineValues` gives the value of `framedTop` for every affine
test $i\colon T\to\operatorname{Spec}R$ and every weight $m\in L.X$.
It is the pullback of $\psi([m])$ along $\ell\circ i$. The line frame
and outer lift on $T$ are the given restrictions. The toral lift can be
any lift on $T$, including one that does not extend over the arc. The open
in `RegularTorusFrame` is $\top$, so no regularity assumption enters here.
