# Return to integral cosets

`profiniteCosets` proves [the integral coset statement](ProfiniteCosets.md).
Write \(N\) for the integral subgroup. The goal for each \(x\in G(L)\)
is to find an open normal subgroup of \(\Delta\) carrying \(x\) into \(xN\),
and a positive power of each \(\delta\in\Delta\) with this property.

In `continuous_rationalConjugate_orbit`, transport the orbit map of \(x\) across
`baseChangeCoeffContinuousMulEquiv`. In coefficient coordinates, evaluation
at each regular function gives the orbit map of a single scalar. The
evaluation topology then gives continuity of the orbit map of \(x\).

The image of the coefficient ring is open by hypothesis, so the integral
subgroup is open by `isOpen_integralPoints_of_isOpen_range`.
Its preimage under the continuous map
\(\delta\mapsto x^{-1}\delta(x)\) is an open neighbourhood of the
identity. Compactness and zero-dimensionality give an open normal subgroup
inside it. The subgroup has finite index, so each element has a positive
power in it. The compatibility of `rationalConjugate` with multiplication
identifies this power action with the corresponding iterate.

This argument needs no invariance of \(N\). When the action preserves
\(N\), the positive power fixes the coset even if it moves \(x\).
This distinction matters for the local Picard quotient in Ngô,
[*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7),
§8.2.3 and Lemma 8.2.4 (printed p. 143), used in Proposition 8.2.5 (p. 144).
