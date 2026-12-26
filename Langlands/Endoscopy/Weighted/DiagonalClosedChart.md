# Local chart with prescribed centre and Frobenius

Given a closed point expansion of the diagonal cover, embed its residue field into the coefficient field $L$ of an `UnramifiedSeries` over a finite field $l$. The map `ClosedExpansion.localMap` composes the resulting expansion with the disc embedding in the local separable closure. Ground field structures are compatible through $l$.

The resulting algebra map is injective and integral, and the invariant parameter has valuation one. Its centre is precisely the chosen maximal ideal $Q$. Indeed for $b\in Q$ the expansion has zero constant coefficient and is divisible by $X$. Integrality of the other factor and the value one of $X$ show that the image of $b$ has positive valuation. The centre is proper and contains $Q$, so maximality gives equality. Thus elements outside $Q$ have value zero.

Assume $|l|$ is the cardinality of the lower residue field and that the order of the deck Frobenius divides the size of the finite local quotient. The chart is equivariant for the homomorphism sending local Frobenius to deck Frobenius. This follows by applying `UnramifiedSeries.equivariant` to the coefficient formula of `ClosedExpansion.frobenius`.
