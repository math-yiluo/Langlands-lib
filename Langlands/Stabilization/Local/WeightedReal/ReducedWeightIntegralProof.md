# Proof of the reduced integral formula

`reducedWeightIntegral` proves `ReducedWeightIntegralStatement`.

For a polynomial map $p$ choose $w$ with $p(w)\ne0$. The zero set in $U$ is contained, for each positive integer $N$, in the sublevel set in $K$ from `realPolynomialSublevel` with the singleton normalizing set $\{w\}$. Its measure times $N$ is therefore bounded independently of $N$, so its measure is zero. The finite list of maps is simultaneously nonzero almost everywhere for each fixed parameter.

Take the coefficients of ordered tuples from `logarithmicWeight`. For each tuple $j$ use `polynomialLogIntegral` with factors indexed by $k\in\mathrm{Fin}(n)$, targets $F_{j(k)}$ and maps $p_{j(k)}$. This allows repetitions. The integral of each monomial times the amplitude is continuous and the density is integrable for every parameter. Take the finite linear combination to get the same properties for $v$.

On the given parameter set, apply the spectral formula at each point outside the null set above. This identifies the weighted amplitude with $v$ almost everywhere. Congruence of integrability and of the integral gives absolute convergence there, and continuity of the extended integral gives the stated limit within the parameter set.
