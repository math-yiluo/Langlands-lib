# Explicit multipliers in the product matching conditions

`PrescribedMeasures` combines `FiniteMeasures` at selected finite places with `ArchMeasures` at all complex places. Write $d$ for `kpCenterDegree` in rank $r+1$. Suppose these measures realize the restricted tensor for the given central characters, with the linear character trivial on the positive split subgroup. Suppose also that the fixed test pairs at the places specified by $Q$ are integral pairs.

`NormalizedScalingsStatement` gives `ProductScalings` for the linear finite multiplier $1$, the covering finite multiplier `finiteMultiplier` (with complex value $nd/|d|_v$), and the constant infinite multiplier $1/d$. This includes the conditions after admissible removals at selected finite places and the matching, smoothness and convolution conditions for infinite factors of successor index.

## Proof

`normalizedScalings` extracts the local character restriction identities from the tensor realization. At a fixed finite place it substitutes the prescribed integral pair, and at other selected finite places it uses the given matching hypothesis. `normalizedFinite` applies in both cases. At infinity `archCentre_characters` verifies the hypotheses on the two characters in `ArchMeasures`. The resulting local matches give the infinite match by triviality of the sign in the totally complex case. Positivity of $1/d$ and the scaling lemmas for inputs and convolution give the remaining conditions.
