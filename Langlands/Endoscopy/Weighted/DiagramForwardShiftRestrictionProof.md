# Restricting the central shift to the elliptic Levi

[`diagramForwardShiftRestriction`](DiagramForwardShiftRestrictionProof.lean)
proves [`DiagramForwardShiftRestrictionStatement`](DiagramForwardShiftRestriction.md).
Write $f:P\to N$ for the cover in `D`, $e$ for `D.coverMap`, and $d$ for
its root bijection `D.index`. The given face `E` has cocharacter $\nu$,
Levi $R\to P$, and Weyl element $u$. The construction first finds the Levi
$S\to N$ using $e\nu$. It then identifies the torus of $S$ so that the
restricted cover and the original central parameter are compatible.

## The two centralizers over the ground field

For each root index $i$ of $P$ and cocharacter $y$, `cover_root` gives
$$
\langle \alpha_{d(i)},e y\rangle=\langle \alpha_i,y\rangle.
$$
Indeed, `D.roots` and `I.ambientRoot` evaluate the two sides using the
same ambient root after writing $y$ in `I.inner` coordinates. Since `D.Based`
identifies the simple systems, `dominant` applies this equality to $\nu$.

The map $e$ commutes with the Galois actions on the cocharacter lattices
(`galois_cover`). To see this, include the target torus into $N$ over $K$.
By `D.torus`, the resulting cocharacter is the composite through the torus
of $P$ and the base change of $f$. Transport commutes with these maps
defined over $F$, and `detect` cancels the monic torus inclusion. The lift
in `E.face` shows that $\nu$ comes from $F$. Thus $e\nu$ is Galois fixed,
and the rational chamber of $N$ identifies this fixedness with the one for
the pinning action (`fixed`).

[`diagramStandardLevi`](DiagramStandardLeviProof.md) now supplies the face
`J` of $S$ in $N$. The cocharacter defining $S$ agrees over $F$ with the
composite of the one defining $R$ and $f$. In `cochar` this follows from
faithfulness of base change to $K$, the two lift identities and `D.torus`.
The two centralizer representations therefore meet the hypotheses of
[`leviCoverRestriction`](LeviCoverRestrictionProof.md). It gives the full
preimage equality and a covering map $q:R\to S$ making the square commute.

## Root and torus comparisons

The roots of the two faces are precisely the roots vanishing on $\nu$ and
$e\nu$, respectively. Hence `indices` restricts $d$ to a bijection $j$ of
these roots. For the Weyl comparison, write $a_*$ for the inverse transpose
`a.coweightEquiv.symm` and $a_I$ for the forward root permutation.
`DiagramLieCoverLattice.weyl_to_G` transports the reflections of $u$ using
`cover_root` and the coroot identity in `D.Based`. This gives $w$ in the
Weyl group of $N$ with $w_* e=e u_*$. Applying this equality to each
coroot, `act_coroot` and injectivity of the coroot map give
$w_I d=d u_I$ (`weyl`).

Write $J_*$ for `J.push` and $A$ for `D.inner`. The smaller comparison is
$$
A_S=J_*^{-1}w_* A.
$$
For a root $i$ of $R$, evaluating root $j(i)$ at $A_S y$ amounts by
`face_root` to evaluating root $d(\mathrm{E.face.index}(i))$ at $w_* A y$.
Moving the action across the pairing introduces $u_I^{-1}$ on the original
root index, exactly the inverse in `E.ambient`. This proves `roots`.

For `lattice_square`, write an arbitrary cocharacter of $R$ in
`E.small.inner` coordinates. The identity `E.inner` and $w_* e=e u_*$
then identify the two composites into the lattice of $N$. To prove `torus`,
postcompose with the inclusion of $S$ after base change. The covering square,
the two face torus formulas and `D.torus` reduce the equality to
`lattice_square`. The base-changed centralizer representation allows
cancellation of the inclusion.

## The central parameter

`toCenter` restricts $J_*^{-1}$ to the central lattice of $N$ because each
root of $S$ is the restriction of a root of $N$. The smaller central map
is `toCenter J` composed with `D.center`. Every Weyl element fixes the
central lattice pointwise (`DiagramActionsProof.weyl_central`), so this
map agrees with $A_S$ on central cocharacters and pushing it forward gives
`D.center` itself. Finally, `face_star` dualizes `J.star` using the perfect
pairing and `J.pairing`. Its restriction `center_star` combines with
`D.star` to give the required equivariance of the smaller central map.
