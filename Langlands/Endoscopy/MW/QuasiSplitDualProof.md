# Proof of quasi-split realization with a prescribed pinned dual

`Langlands.Endoscopy.MW.quasiSplitDual` proves
[`QuasiSplitDualStatement`](QuasiSplitDual.md).
The argument adapts the constructions in
`Langlands.Stabilization.Elliptic.QuasiSplitRealization.PinnedDescent`
and `PinnedDual` to arbitrary fields of characteristic zero, retaining information on the
splitting field and allowing any geometric pinning.

Dualize the based root datum of the given pinning $p$ and transfer its
Galois action to the pinned split Chevalley group over $K$. Pinned Galois
descent (`galoisTorusSolution`) gives the quasi-split group $H$ with a
torus and a comparison of based root data. The comparison intertwines
the flipped prescribed action with the star action by
`starAction_intertwine` and the conjugation formula for the split model.

The ordinary Galois action preserves the base because it is conjugate
by the descent comparison to the given based action on the split model.
Use `QuasiSplitPinnedRealization.exists_compatibleVectors` to choose
compatible vectors on the simple root lines. Both before and after this
change the star action agrees with the same ordinary action. Thus the
comparison still intertwines the actions.

For a pinning over the algebraic closure, first use `exists_lift` to
extend the original descent data to the closure. Compose the finite
comparison with this lift and the based comparison from
`starActionIndependence` to the specified pinning. Compatibility of
restriction with the field inclusion gives the required intertwining
for the inflated action. In detail, let $u$ be the finite comparison,
$f$ the comparison for the lift and $g$ the change to the specified
pinning $d'$. If $\psi$ denotes the flipped action, then for every
absolute Galois element $\tau$ the composite satisfies
$$
 (g\circ f\circ u)\circ\psi(\tau|_K)
 = \operatorname{star}_{d'}(\tau)\circ(g\circ f\circ u).
$$
Only $g$ depends on the specified pinning. Its base need not be stable
under the ordinary Galois action.

In both cases `comparePinnedDual` dualizes the resulting based comparison
back to the complex side. The identities `flip_intertwine` and
`comp_eq_conjAut_comp` give equivariance for the complex split model.
Finally `lift_intertwine` gives equivariance of the pinned group
isomorphism itself.
