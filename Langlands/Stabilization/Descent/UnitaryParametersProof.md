# The ordinary parameter and its linear action at the unitary identity

`PrenormParameters.unitaryParameters` proves
[`UnitaryParametersStatement`](UnitaryParameters.md) for every
`UnitaryOrbit.Chart` $C$. Write $a=C.a$ and $m=C.m$. The
[unitary transport calculation](UnitaryTransportProof.md) gives a transporter $y$
with $m(y)=g(a)$ and $m(C.q\,y)=d$. Since $m$ is the composite of the
inverse geometric isomorphism with the injective matrix representation
$C.ρ$, every $x$ with $m(x)=g(a)$ equals $y$. Thus the endpoint $q=C.q\,x$
has matrix $d$. If $q$ were special, `C.missed` would forbid $x$ itself
from transporting the identity to $q$.

Fix any frame $A$ whose torus contains $q$. By definition $q$ is the
translate by $x$ of the geometric point of `unitaryPoint C`. Hence the
[ordinary parameter theorem](OrdinaryParametersProof.md) gives a unique
positive parameter satisfying `Readout` at this $x$. For every such $p$
it identifies the class of $p$ with `chiOrd` at the stable class of the
identity and gives `BasedAction p q`, including the action on the
connected centralizer and on torus coinvariants.

For $\sigma\in\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)$ write
$z_\sigma=C.D.z\,\sigma$ and $\mu=p.\mathrm{val}.\mathrm{mu}$.
The first equality in `BasedAction` is
\[
  \omega(\sigma)\sigma(\mu)=[z_\sigma]\mu.
\]
In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.1.2, p. 752, the calculation following (2) has an inverse
central factor on the origin. This accounts for the positive power of
$z_\sigma$ in the linear action above. Take torus points $s,t$ from
`centralTwist_represents` and `Readout`, respectively. The inclusion
sends $st$ to $z_\sigma q$ and the coinvariant map sends it to
$[z_\sigma]\mu$, since both maps preserve multiplication. In the chart,
the scalar formula for $m(z_\sigma)$ now gives
\[
  m(z_\sigma q)=(\operatorname{shift}(a,\sigma) I_4)d
    =\operatorname{shift}(a,\sigma)\,d.
\]
This computes the matrix of the representative before passing to
coinvariants and uses no choice of diagonal frame.
