# Prescribing a covered central average

`KPTraceCoverData.HasDetectingLocalPairWith` adds a predicate $Q$ on the covered central average to `HasDetectingLocalPair`. For each choice of central Haar measures, a single pair of tests must satisfy both the original detection and matching requirements and $Q$. The original requirements are a nonzero ordinary trace, the local regularity and kernel conditions, orbital matching with two supercusp tests at the distinguished place, pointwise power matching elsewhere and elliptic support at the auxiliary place.

The condition applies after averaging, so it can prescribe a matrix coefficient in the presence of a change of central Haar measure. `HasDetectingLocalPair.with_condition` gives the new condition for any universally true predicate. `HasDetectingLocalPairWith.forget` discards it. Both use the same two tests.
