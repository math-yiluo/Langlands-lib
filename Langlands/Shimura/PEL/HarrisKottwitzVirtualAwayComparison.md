# The adelic difference of the away forms

For the regular rational entry $\gamma_0$ of a Kottwitz triple with matching away components, let $S=K[\gamma_0]$, let $F$ denote the prime-to-$p$ finite adeles of $\mathbb Q$, and suppose the ambient algebra $A$ is division. Fix an arbitrary virtual reference and the transition compatibility for Weil pairings. `VirtualReference.AwayComparison` records the following data used to compare polarizations in Kottwitz, *Points on some Shimura varieties over finite fields* (1992), Lemma 18.1.

* A frame $\eta$ intertwines the left $A$-action and right $S$-action on $F\otimes A$ with the reference actions. A coordinate on the Tate twist expresses the reference pairing in this frame as $B$.
* A unit $d$ of $F\otimes S$ is fixed by the extended conjugation. With $w$ the chosen away conjugator, it satisfies
  $$B(xw,ywd)=H(x,y),$$
  where $H$ is the base change of the Hodge form and $d$ acts through the inclusion into $F\otimes A$.

`nonempty_awayComparison` takes the frame supplied with the reference. The prime-local base makes all prime-to-$p$ integers invertible, giving a coordinate on the twist by rationalizing a geometric integral basis. The framed polarization is perfect and alternating by rational Weil duality and alternation. Functoriality of the pairing transports the two adjunction identities of the reference. On the left this gives the Hodge algebra involution, extended from $A$ by tensor induction. On the right it gives the original involution restricted to $S$. The comparison `KottwitzTriple.exists_awayHodge_change` now supplies the fixed unit and the displayed identity.
