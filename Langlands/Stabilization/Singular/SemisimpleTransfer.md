# Signed transfer including empty source classes

`SemisimpleTransferStatement` gives a conditional form of Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §9.3, pp. 392–393, equation (9.3.1). Fix two geometric classes presented by `SemisimpleDatum` on affine groups locally of finite type with right invariant adelic Haar measures. Use quotient measures from $m,n$ and tests $\varphi,\psi$ satisfying `IsAdelicTestFunction`. For each matching source class $b$ take a projected adelic obstruction character $\omega_b$ with respect to the specified component identification and evaluations. Assume the obstruction product normalization `IsObstructionNormalization` for the factors $\Delta$ at $\kappa$, as in §6.10.

The two local hypotheses concern the specified pair of tests.

* If a source class matches at every place, assume `IsSliceTransfer`. This uses the weighted source and stable target local signed distributions on successive slices at cofinally many finite levels and the unit equations away from each such level.
* For every place $v$ with no matching source class, assume `HasVanishingSlices` at $v$. Fix a family of target unit subgroups. At arbitrarily large finite levels $S$ ordered by inclusion, require a target `OrbitMeasureSystem` with this family and the given adelic quotient measures. Whenever $v\in S$, restrict $\psi$ by inserting identities outside $S$ and fix all variables except $v$. The signed local target distribution with trivial weight must give zero on each resulting slice. This is the local transfer equation with empty source sum. It requires no source measure system based at an adelic point.

Then for all choices of representatives the signed stable sum `stableOrbitalSum` on the target equals
$$
 \sum_b \omega_b(\kappa) e(b) O_b(\varphi).
$$
Here $b$ runs over the ordinary adelic classes matching the source datum. The existence criterion `SemisimpleSolubilityStatement` explains why a missing source class is detected at a place. At a level containing that place, comparison with the zero test in one variable annihilates the full target product distribution. This deduction extends the nonempty comparison of `SmoothTransferStatement`. The statement assumes the local correspondences with the indicated normalizations. It does not construct endoscopic class data or a transfer partner.
