# Local duality in cameral coordinates

`cameralCharacter` proves `CameralCharacterStatement` from
`TorusDualityStatement`, `KappaCharacterStatement` and
`Ngo.CameralLatticeStatement`. The cameral torus $J$, frame $s$, lift $x$
and monodromy $\pi$ satisfying the two transport identities are given.

Apply the lattice hypothesis over the separable closure $K$ at $(s,x)$ to
obtain a chart. For **any** such chart $L$, write $L_*$ for `L.cochar`
and $\tau$ for `cocharacterAction ((weylLift a).comp π)`. The identity
`L.galois_cochar hπ` says exactly that
$$
  \sigma(L_*\nu)=L_*(\tau(\sigma)\nu).
$$
Indeed, `torusAction` is the Galois representation on cocharacters, and
$\tau(\sigma)$ uses the inverse coweight map of `weylLift a (π σ)`.
The comparison `J.torus.isTorus` supplies the field torus hypothesis.
We can therefore apply `KappaCharacterStatement` with torus duality and
these coordinates. Its first conclusion gives the unique isomorphism
from `Components τ` to the complex characters of `TorusH1 F K J.group`
normalized by `IsKappaCharacter`. Its second gives the unique character
for each $\kappa$ in `fixedDual τ` and a rule for changing coordinates.

For $q$ in the Weyl semidirect product, apply the lattice hypothesis again
at the translated frame and `W.moveLift s x q`. Put
$u_q=$ `(weylLift a q).coweightEquiv.symm`. For every chart $L'$ there,
`L.cochar_change q L'` gives $L'_* = L_* \circ u_q$ pointwise. By the
definition of `changeParameter`, the new parameter has value
$\kappa(u_q\nu)$ at $\nu$. These are precisely the two premises of the
change rule. It gives the equivalence of the two `IsKappaCharacter`
predicates for every character $\chi$ of the same cohomology group.
The rule applies to any integral automorphism $u_q$, so it requires no
commutation of $u_q$ with the original Galois action.
