# Real Levi distributions on a right convergence cone

`RealLeviCharacters.HasIntegrableLeviMajorants` gives the integrability required to exchange finitely many compact Levi derivatives and measures with the standard intertwining integral. The character growth bounds and the archimedean majorant theorem supply this property on a right cone for every fixed derivative order.

Let $Q$ give a Levi quotient and let $L$ bound the lengths of the concatenated derivative words in its finitely many product terms. At a parameter with integrable Levi majorants through order $L$, suppose $A$ realizes the coarse intertwining integral and the fine integral of a compact-finite input $f$ is a smooth function $w$. Then `RealLeviDistributions.integral_value_eq` identifies $A$ applied to the quotient of $f$ with the permuted distribution transform of $w$. The proof uses smoothness of $w$ and the majorants to exchange the distribution transform with integration.
