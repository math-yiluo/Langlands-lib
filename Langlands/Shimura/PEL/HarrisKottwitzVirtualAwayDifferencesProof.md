# Constructing the local differences away from the residue characteristic

The proof of `harrisKottwitzVirtualAwayDifferences` uses `VirtualReference.nonempty_awayComparison` to choose a reference frame $\eta$, a coordinate on the Tate twist, and an adelic unit $d$ in the commutant fixed by the involution $c$. If $B$ denotes the framed reference pairing and $w$ the away conjugator, then
$$B(xw,ywd)=H(x,y)$$
for the prescribed Hodge form $H$.

The fixed field is the field of invariants of the restricted involution. This involution acts by the nontrivial CM conjugation on the centre. Apply `VirtualAway.nonempty_representatives` to write the component of $d$ at each away place $v$ as the component of $b_v c(z)z$ with $b_v$ a fixed-field unit and $z$ one adelic unit. The $b_v$ equal one outside a finite set and yield self-adjoint changes via `VirtualChange.ofFixedUnit`.

Use the frame $x\mapsto\eta(xwz)$, with the commutant included in the ambient adelic algebra. Right multiplication preserves the left action. The conjugator relates the two Frobenius entries and $z$ commutes with the rational entry, giving the required Frobenius relation. For the polarization equation, functoriality and the adjoint property of the reference give the right-action adjunction. Tensor induction extends it to $z$. Consequently the pairing after changing by $b_v$ evaluates to the component of $B(xw,yw b_v c(z)z)$. Evaluation of an adelic linear functional depends only on the component of its argument at $v$, so this is the component of $B(xw,ywd)$, as required.
