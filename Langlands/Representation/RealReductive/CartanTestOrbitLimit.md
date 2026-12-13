# Pointwise convergence at regular elements

`invariantIntegral_regular_limit` assumes `RegularOrbitalWeightIntegrableStatement R`.
The role of this premise is to handle the integrals on individual regular
orbits in Wallach, *Real Reductive Groups I* (1988), 7.4.4–6, printed
pp. 245–247. The argument here accounts for the two quotients in the
Library formulations.

Let $\gamma$ be the element below a regular point of the ρ-cover of the
elliptic Cartan $T$. One-dimensionality of the root spaces and the root
character criterion give regularity of $\gamma$. The Cartan subalgebra
equals the fixed subalgebra, so $T$ has finite index in the full centralizer
$Z$ of $\gamma$ in $^0G$. The centralizer is compact as a finite union of
translates of the compact subgroup $T$. Its Haar measure is right invariant,
so we can choose compatible measures on $Z\backslash {}^0G$ and
$T\backslash Z$, transporting the given measure on $T$ to its copy in $Z$.
The finite-fibre projection formula identifies the pushforward of the given
measure on $T\backslash {}^0G$ with the measure on $Z\backslash {}^0G$
multiplied by the finite mass of $T\backslash Z$. Thus the assumed integrable
orbital weight pulls back to an integrable function $W$ on the Cartan quotient.

For the resulting exponent $r$, the norm of the orbit function of $f$ is
bounded by $q_{[],[],r}(f) W$ by `HarishChandraSchwartz.norm_le_of_nu`.
The orbit function is continuous by descent, hence integrable by this bound.
Subtracting two orbital integrals now gives the integral of the difference.
The norm of that integral is at most the same seminorm of the difference
times the integral of $W$. This proves convergence along any sequence
converging in the Schwartz seminorms. Multiplication by the sign and Weyl
denominator at the fixed point preserves both conclusions.
