# The orbital integral in full Levi coordinates

`parabolicOrbitalVanishing` proves `ParabolicOrbitalVanishingStatement`.
This is the step from constant terms to orbital vanishing in Harish-Chandra,
*Discrete series for semisimple Lie groups II* (1966), §33, Theorem 11,
printed p. 78, under the explicit hypotheses on the measure and the Lang map.

Continuity of the orbit function and of the coordinate map allows the given
quotient measure identity to pull the integral back to ${}^0L\times N\times K$.
If the product integrand fails to be integrable, the Bochner integral is zero
by definition. Otherwise apply Fubini, integrating first over $N$ for almost
every $l\in{}^0L$ and then over $K$.

For $\gamma=t\exp Y$ the split exponential commutes with the Levi, so at
$(l,n,k)$ the orbit function is

$$
f(k^{-1}n^{-1} z_l n k),\qquad z_l=l^{-1}tl\exp Y.
$$

The compact subgroup lies in ${}^0G$. Consequently
`integral_nilradical_conjugation_eq_zero` applies to the two-sided translate
by $k^{-1},k$ at $z_l$ using the assumed injectivity. This gives zero for
every inner integral and hence for the orbital integral.
