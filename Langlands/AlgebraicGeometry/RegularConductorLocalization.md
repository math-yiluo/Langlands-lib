# Localization at a regular conductor element

Let $A\to B$ be an injective ring map and let $c\in A$ satisfy
$cB\subseteq A$ in $B$.

If the image of $c$ is a non-zero-divisor in $B$, every non-zero-divisor
of $A$ stays a non-zero-divisor in $B$. Indeed, an element killed by such
a divisor in $B$ can be multiplied by $c$ to move the equation to $A$,
where cancellation applies. `fractionRingEquivOfRegularConductor`
identifies the total quotient rings. A fraction in the total quotient
ring of $B$ can be represented over $A$ by multiplying both numerator
and denominator by $c$.
[Stacks Project, Tag 0C1V](https://stacks.math.columbia.edu/tag/0C1V)

If the algebra $B$ is finite over $A$ and integrally closed in its total
quotient ring, `integralClosureEquivOfRegularConductor` identifies $B$
with the integral closure of $A$ in the common total quotient ring. Each
element of $B$ is integral over $A$. Conversely an element integral over
$A$ is integral over $B$ in that ring and therefore belongs to $B$.
`exists_algEquiv_of_regularConductors` transports the resulting
integral closures under an isomorphism of their base algebras.
