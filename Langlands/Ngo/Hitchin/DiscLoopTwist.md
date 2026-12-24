# Transport of disc twists to framed loop torsors

This comparison is derived from the definitions of the local Picard action
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.3, pp. 41–42,
and its use for the disc factors of §4.15.1, pp. 84–86. It treats the change
of structure groups needed when the disc is first viewed as a scheme over
the curve and then as a disc with specified loop group data.

Fix disc groups $H,K$ and isomorphisms $e,d$ from them to the base changes
of $J,G$ in the loop construction. Let $P$ be a $K$-torsor on the disc
with point $p$ over the puncture, equipped with an auxiliary $H$-action.
`DiscLoop.framed` changes the group and retains the point. Given a map
$\theta:J\to G$, `FrameLaw` requires that the two actions commute and that
at every pullback of $p$ the auxiliary action in the new coordinates be
multiplication by the inverse of the image under $\theta$. The inverse is
for the diagonal quotient convention on left torsors.

`FrameLaw.integral` restricts scalars on the auxiliary action along
$e^{-1}$. For an $H$-torsor $R$ with puncture point $r$, `FrameLaw.twist`
turns a quotient $W$ of $R\times P$ into a twist for that integral action.
The proof rewrites invariance and equivariance by the change of group
formulas. The underlying quotient map and the isomorphism after pullback
to $R$ are unchanged.

With affine $J,G$, flat $J$, existence of twists and a stable locus,
`FrameLaw.act_val` computes the loop Picard action on classes using any
output isomorphism carrying the distinguished point to $W.q(r,p)$.
`act_val_of_maps` allows the input representatives to have their own
torsor isomorphisms, as in a simultaneous comparison obtained from gluing.
These equalities use `Loop.Picard.act_val` and the relation defining the
Grassmannian. For a Springer datum with separated target, flat $J$ and
$\theta$ fixing the reference section, `twistSection` uses
`SpringerDatum.Sections.twist` and transports the descended section along
the output isomorphism. The coordinates, action at the frame and comparison
isomorphisms are inputs to this construction.
