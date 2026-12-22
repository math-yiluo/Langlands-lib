# The twisted dual and the twisted L-space

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.1.4, pp. 7–8, specifies the dual group, the semidirect product with the
Weil group, and the contravariant dual of the twist. The algebraic formulas
use the Weil group through its homomorphism to the absolute Galois group.
Here $W$ can be any group with such a homomorphism $\rho$. The result concerns
the group laws and pinning coordinates. It does not assert topological properties
of $W$ or construct $\rho$.

`DualGroup d` is `Ngo.complexDual` of `LocalDuality.pinningDatum d`. This
uses the split complex group for the dual based root datum. `DualPoints`
is its group of complex points. The star action on the full based datum acts
by pinned lifts on the dual group. `dualWeilAction` restricts this action on
points along $\rho$ and `LGroup` is the resulting semidirect product.

If $a$ is `pinnedTwist d θ`, the pinned dual lift for the twisting operation
is indexed by $a^{-1}$. Indeed the forward cocharacter action is the inverse
of `a.val.coweightEquiv`. On a torus point $\kappa$ the dual twist sends its
value at $\nu$ to $\kappa(\theta_*\nu)$. `DualTwistStatement` includes this
formula, connected reductivity of the dual, the reversed composition law,
the ordinary specialization, independence of origin and preservation of
finite order. `twistedDual` uses the resulting automorphism on points in
`TwistedSpace.ofAut`.

The twist commutes with the Weil action. The statement gives a unique
automorphism $A$ on the L-group extending the dual twist and fixing the Weil
section. It sends $(g,w)$ to $(\widehat\theta(g),w)$. The twisted L-space
is `TwistedSpace.ofAut A` and its right action on the embedded dual agrees
with that of `twistedDual`.

For $y$ in the dual group, `weilSectionAt` is $w\mapsto y(1,w)y^{-1}$.
The coordinates of $(g,w)$ relative to this new section are
$(g\,w(y)y^{-1},w)$. In the old twisted chart the new origin has coordinate
$y A(y)^{-1}$, called `twistAt`. Its adjoint fixes the new Weil section and
acts on the dual by $\operatorname{Int}(y)\widehat\theta\operatorname{Int}(y^{-1})$.
The formulas apply in particular to the image of a simply connected cover
point as used in I.1.4.
