# The inverse twist on the dual torus

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.5, p. 9, use the fixed torus of the dual twist and the action
of invariant Weyl elements. `DualTorusActionStatement` relates these
actions to the integral root datum and to the point convention of
`TwistedTransferFactor.pullDual`.

For an automorphism $a$ of a root datum with weight and coweight lattices
$X,Y$, `dualTorusAut` acts on the complex torus with character lattice
$Y$. Its pullback on characters is the contravariant coweight map of $a$,
and its pushforward on cocharacters is the weight map of $a$. In the
coordinates $\operatorname{Hom}(Y,\mathbb C^\times)$ this is `dualAction`.
If $a$ preserves the base, the action agrees under the torus inclusion
with `dualPinnedAction` on the whole complex dual group.

For a rational chart automorphism $\theta$ with geometric pinning data,
let $a$ now denote the pinned lift of `pinnedTwist` and $b$ the inverse
of `pinnedTwist` on the based datum. The weight action of $b$ is pullback
by the torus map of $a$. The dual point action of $b$ is therefore
`pullDual` of that same torus map. This specifies the direction of the
inverse used in `dualSchemeTwist`.
