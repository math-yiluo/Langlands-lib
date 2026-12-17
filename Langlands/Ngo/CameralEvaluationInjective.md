# Detecting fixed points on the regular locus

`Cameral.evalPoint_injective` shows that one lift $x:B\to A$ detects
points of the fixed Weil restriction if the discriminant is invertible in
$A$. Here $B$ is the toral algebra and $R$ its Weyl invariant subring.
This is the injectivity part of evaluation for a trivialized Weyl torsor.
The proof works directly in $T=B\otimes_R A$, including for nonreduced
$A$.

First consider a relation $\sum_w c_w i(w b)=0$ for every $b\in B$,
where $i:B\to T$ is the first structure map. We show $c_1=0$ by
induction on the finite set of indices containing the identity. For a
nonidentity index $w$ and any $a\in B$, multiply the relation by $i(w a)$
and subtract the relation at $ab$. The resulting coefficient at $w$ is
zero. Induction gives $c_1 i(w a-a)=0$. By `toralWeylFree` the ideal of
these differences contains a root form and therefore the discriminant.
Its image is a unit, proving the claim.

Suppose $z\in T$ evaluates to zero at every translate of the chosen lift.
For each $b\in B$, sum all translates of $z i(b)$. This sum lies in the
image of $A$ by tensor induction, since on pure tensors the first factor
of the sum is invariant. Evaluation is the identity on this copy of $A$
and kills every summand, so the sum is zero. Applying the relation above
to $c_w=w z$ gives $z=0$. For equivariant points that agree at $x$, the
difference of their values at each character has the required vanishing
at all translates by equivariance.
