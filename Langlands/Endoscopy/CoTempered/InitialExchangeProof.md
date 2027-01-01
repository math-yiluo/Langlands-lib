# Sign exchange on an isolated length-one class

[`initialExchangeOnSupport`](InitialExchangeOnSupport.md) proves the
isolated sign calculation in Atobe–Mínguez, *The explicit Zelevinsky–Aubert
duality*, Proposition 5.4, p. 398, in the conditional form used for AGIKMS,
Lemma 7.2.2(2), p. 123. Write $[s]$ for the basis vector at $j(s)$ and
$\phi(s)$ for its parameter. A dual member $\widehat s$ must satisfy
$j(\widehat s)=a(j(s))$. The proof produces such a member with the same
parameter and the opposite generator value at $(b,1)$.

## Removing a pair

Induct on $k$ where $2k$ is the positive multiplicity of $(b,1)$ in
$\phi(\sigma)$. `InitialRankOneOnSupport.remove` gives a member $t$ with
$[\sigma]\le I[t]$. `PairRestriction` gives
$\phi(\sigma)=\phi(t)+2\cdot(b,1)$ and equality of generator values on
$\phi(t)$. Thus $(b,1)$ has multiplicity $2k-2$ there and is the only
possible block on the line $b$. Other length-one multiplicities remain
at most one.

The lemma `descend` preserves the multiplicity bound and derivative
vanishing for every occurring $(c,d)$ of length at least two. Necessarily
$c\ne b$. For $d>2$ the block of length $d-2$ required by the derivative
criterion survives removal, as do the generator values at both lengths.
For $d=2$ the criterion uses only the value at length two, also unchanged.

## The first pair

When $k=1$, the member $t$ satisfies `InitialDiscrete` and its parameter
has no block on $b$. The inequality $[\sigma]\le I[t]$ from removal is
exactly the witness for `InitialRankOneOnSupport.atMember`. It gives
$I[t]=[x]+[y]$, opposite generator values at $(b,1)$, the two bounds
$[t]\le F[x],F[y]$ and the alternating identity for $\sigma$. A zero
column could supply no such witness.

The lemma `base` shows from the coefficients that $\sigma=x$ or
$\sigma=y$. In the first case write $F[x]=[t]+w$ with $w$ effective.
The alternating identity gives

$$[x]+[a(j(x))]=IF[x]=[x]+[y]+Iw,$$

where $[a(j(x))]$ here denotes the basis vector at the displayed index.
Cancel $[x]$ and evaluate at $j(y)$. The right side is at least one,
so $a(j(x))=j(y)$ by the lemma `other`. For $\sigma=y$ interchange the
two terms. In either case the dual member occurs in $I[t]$ and
`PairRestriction` gives $\phi(\widehat\sigma)=\phi(\sigma)$. This
argument needs no exact multiplicity for $F[x]$ or $F[y]$.

## Further pairs

When $k\ge 2$, the induction hypothesis gives $\widehat t$ with the
same parameter as $t$ and the opposite value at $(b,1)$. Commutation of
Aubert duality with induction gives

$$I[\widehat t]\,(a(j(\sigma)))=I[t]\,(j(\sigma))\ne 0.$$

`PairRestriction` at $\widehat t$ now supplies $\widehat\sigma$ with
parameter $\phi(\widehat t)+2\cdot(b,1)=\phi(\sigma)$. Since $(b,1)$
still occurs in $\phi(t)$, character restriction identifies the values of
$\widehat\sigma$ and $\sigma$ there with those of $\widehat t$ and $t$
respectively, giving the sign change.

Finally `InitialRankOne.onSupport` applies an unconditional splitting
rule at each witnessed constituent and retains removal and alternation.
This gives [`initialExchange`](InitialExchange.md) by specialization.
