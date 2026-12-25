# Proof of the sign exchange

`initialExchange` proves [InitialExchangeStatement](InitialExchange.md), the isolated last step in the proof of Atobe–Mínguez, *The explicit Zelevinsky–Aubert duality*, Proposition 5.4, p. 398, used for the character in AGIKMS, Lemma 7.2.2(2), p. 123. Write $[\sigma]$ for the basis vector at $j(\sigma)$ and $\phi(\sigma)$ for the parameter. If some member $\tau$ has $j(\tau)=a(j(\sigma))$, call it the dual $\widehat\sigma$.

The proof is by induction on $k$, where $2k$ is the multiplicity of $(b,1)$ in $\phi(\sigma)$. Positivity excludes $k=0$.

**Removing one pair.** `InitialRankOne.remove` gives a member $t$ with $[\sigma]\le I[t]$. `PairRestriction` at $t$ then gives $\phi(\sigma)=\phi(t)+2\cdot(b,1)$, and the generator values of $\sigma$ and $t$ agree on $\phi(t)$. So $t$ has multiplicity $2k-2$ at $(b,1)$, the class $b$ still occurs only at length one, and the other length-one multiplicities are still at most one. The private lemma `descend` shows that every block of $\phi(t)$ of length $d\ge 2$ still has multiplicity at most one and vanishing full derivative. Such a block lies over a class different from $b$, so the block of length $d-2$ that the derivative criterion `Criterion.deriv_eq_none_iff` asks for in $\phi(\sigma)$ is also in $\phi(t)$. The generator values entering the criterion are unchanged.

**The first pair ($k=1$).** Now $b$ is absent from $\phi(t)$, and $t$ satisfies `InitialDiscrete`. Applying `InitialRankOne.atMember` with $[\sigma]\le I[t]$ gives $I[t]=[x]+[y]$, where the values of $x$ and $y$ at $(b,1)$ are opposite and $[t]\le F[x]$, $[t]\le F[y]$. Since $[\sigma]\le I[t]$, the member $\sigma$ is $x$ or $y$. Suppose $\sigma=x$ and write $F[x]=[t]+w$ with $w$ effective. The accompanying alternating formula gives

$$[x]+[\widehat x]=IF[x]=[x]+[y]+Iw.$$

Cancel $[x]$ and evaluate at $j(y)$. The right side is at least one there, so $a(j(x))=j(y)$, that is, $\widehat x=y$. Its value at $(b,1)$ is therefore the negative of that of $x$. The case $\sigma=y$ is the same with $x$ and $y$ exchanged (private lemmas `other` and `base`). No numerical formula for the Jacquet multiplicity is used. As $[\widehat\sigma]$ has a nonzero coefficient in $I[t]$, `PairRestriction` gives $\phi(\widehat\sigma)=\phi(t)+2\cdot(b,1)=\phi(\sigma)$.

**More pairs ($k\ge 2$).** The induction hypothesis applies to $t$ and gives $\widehat t$, with $\phi(\widehat t)=\phi(t)$ and the opposite value at $(b,1)$. Commutation of Aubert duality with induction, `AubertDerivative a I I`, transports the coefficient:

$$I[\widehat t]\,(a(j(\sigma)))=I[t]\,(j(\sigma))\ne 0.$$

`PairRestriction` at $\widehat t$ then gives a member $\tau$ with $j(\tau)=a(j(\sigma))$ and $\phi(\tau)=\phi(\widehat t)+2\cdot(b,1)=\phi(\sigma)$. Since $(b,1)$ still occurs in $\phi(t)$, restriction of the character gives $\mathrm{gen}_\tau(b,1)=\mathrm{gen}_{\widehat t}(b,1)=-\mathrm{gen}_t(b,1)=-\mathrm{gen}_\sigma(b,1)$.
