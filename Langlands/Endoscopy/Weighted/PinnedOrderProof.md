# Coprimality of the pinned order

`pinnedOrder` proves `PinnedOrderStatement`, the order bound used in the
semidirect product construction of Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §4.2, p. 142. The argument uses the character
lattice of the split torus in the pinning.

Write $A$ for pullback on the character lattice. By induction, $A^n$ is
pullback by the restriction of $\theta^n$ to the torus over $L$, and
the differential of this power sends every pinned simple root vector
to a pinned simple root vector. If $A^n=1$, characters detect that the
restriction is the identity. Then `hom_eq_of_torus_of_rootVector` gives
the identity on the whole group over $L$. Faithfulness of base change
along the field extension gives $\theta^n=1$ over $F$. Conversely, when
$\theta^n=1$, cancellation of the closed torus inclusion shows that the
restriction is the identity, hence $A^n=1$.

If the residue characteristic $p$ divides the order of $\theta$, write
that order as $pk$. Then $A^k$ is nontrivial with $p$-th power one.
Passing from an integral matrix to its rational image preserves both
properties. By `Unramified.primeOrderDimension`, the rank of the torus
is at least $p-1=\varphi(p)$. Embed $L$ into an algebraic closure of $F$
and extend the split torus and its inclusion to that closure.
`WaldspurgerGroupBound` at $m=p$ now gives $p e_F+1<p$, impossible
since the ramification index $e_F$ is positive.

`TwistedLeviModel.coprime_pinned_order` specializes this argument to the
pinning over the inertia fixed field.
