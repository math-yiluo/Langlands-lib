# Summable comparisons with prescribed covering central character

`kpTraceCentralFamily` proves `KPTraceCentralFamilyStatement`. Assume the torus, skew symmetry and radical hypotheses of `KPTraceCommonCenterStatement` and fix a unitary linear central character and a compatible genuine covering central character. Suppose a function of linear tests equals a summable weighted sum of traces of genuine irreducible admissible unitarizable covering representations for every centrally matching pair.

For matching pairs whose covering test projects to elements with determinant an $n$th power, the comparison holds with a subfamily of the original indices and the original weights on that subfamily. Each retained representation is replaced on the same vector space by one with the prescribed full central character. The replacements remain genuine, irreducible, admissible and unitarizable. Each retains the original trace on these covering tests and inherits square-integrability modulo the center whenever the original representation has it.

## Derivation

`kpTraceScalarRestriction` selects a subset of indices with the required scalar-power action. Its summable comparison holds on all matching pairs. Compatibility identifies this action with the restriction of the prescribed covering central character. Apply `kpTraceCommonCenter` for each selected index and choose replacements simultaneously. On determinant-power support the summands are individually unchanged, so both summability and the identity pass to the new family.
