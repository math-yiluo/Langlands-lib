# Increasing derivatives on one Weil class

`initialAscent` proves [InitialAscentStatement](InitialAscent.md). It isolates the increasing string in Atobe–Mínguez, Proposition 5.4, p. 398, used in AGIKMS, Lemma 7.2.2(2), p. 123. Write $[\sigma]$ for the basis vector at $j(\sigma)$, and let $D_d$ denote the ordinary derivative for class $b$ at exponent $(d-1)/2$.

The starting hypothesis gives $D_1^k[\sigma]=m[\sigma_0]$ for an arbitrary $m>0$. It also specifies removal of all $2k$ copies of $(b,1)$ and preservation of the remaining generator values. The proof uses no numerical formula for $m$.

For each original block $(b,2i+1)$, `ascend` constructs a member $\tau_i$ after the steps through exponent $i$. The coefficient is still $m$, and the parameter satisfies

$$\phi(\tau_i)+(2k-1)\{(b,1)\}+\{(b,2i+1)\}=\phi(\sigma).$$

The current length $2i+1$ is absent over $b$ by the multiplicity bounds. Among the surviving blocks, the generator values are negated exactly over $b$ below that length. At $i=0$ the two terms added back account for all $2k$ length-one blocks. This also handles $y=0$, when the positive string is empty and no block over $b$ survives.

For the induction step, vanishing of the original full derivative at length $2i+3$ gives a predecessor at $2i+1$ with a different generator value. The values square to one, so they are opposite. In $\tau_i$ the predecessor is missing and the higher block has multiplicity one. The criterion therefore gives a nonzero derivative. It lowers the higher block to $2i+1$ and carries its sign along, negating the original value there. Oddness rules out any intervening length over $b$. The assumed multiplicity-one formula and linearity carry $m$ through the step.

At the maximum $2y+1$, every surviving length over $b$ lies below the removed block. Finally `inherit_reduced` verifies the multiplicity bound and vanishing for all surviving lengths at least two. Required predecessors persist, including length one when length three survives. The two values at each such pair of neighbors are both negated or both unchanged. A length-two block belongs to a different class and keeps its value $-1$. Thus the criterion still gives vanishing.
