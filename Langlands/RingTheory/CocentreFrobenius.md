# Prime powers in the additive cocentre

Let $R$ be a unital ring of prime characteristic $p$. In the additive quotient
$R/[R,R]$, the rule $[x]\mapsto [x^p]$ defines an additive endomorphism
`TwistedCocentre.frobenius p`. Its $n$-fold iterate sends $[x]$ to $[x^{p^n}]$.
Here we take the twist in `TwistedCocentre` to be the identity.

This is an elementary construction for studying the trace of powers. The
finite sum identity `sum_cyclic_eq_sum_constant` also applies to targets
other than a cocentre. It assumes that $p$ annihilates the additive target
and that the summand on words of length $p$ is invariant under rotation.
On the nonfixed words in each fibre, rotation has $p$-th power the identity
and no fixed point. The fixed point congruence therefore makes the size
of each such fibre divisible by $p$. A fixed word is constant since
successive rotations carry the initial index through all positions.

Expand a power of a finite sum into ordered products by splitting off the
first letter of each word. Passing to the cocentre makes each product
invariant under rotation, so only the constant words contribute. Applying
this calculation to a two-letter alphabet gives additivity. Finally,
$(ab)^p$ and $(ba)^p$ have the same class by moving a factor around the
product, so this additive map factors through the quotient. Iteration now
follows by the power law.
