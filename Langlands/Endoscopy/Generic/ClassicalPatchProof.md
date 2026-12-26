# Proof of the classical orbit patch calculation

The theorem `classicalPatch` proves `ClassicalPatchStatement`.

The auxiliary result `matrixOrbitPatch` handles both groups. Use the
continuous linear inclusion of the Lie algebra and the homomorphism from the
group to the ambient algebra of matrices. Finite dimensionality gives
completeness and a compact open exhaustion. Choose an auxiliary compact open
subgroup from this exhaustion and apply `exponentialHaar` with right
invariance supplied by unimodularity. This gives the positive scalar \(c\)
and volume identities for the chart and its conjugates. The auxiliary
subgroup is chosen before \(x\), so the same scalar works for all the orbits.

For a nilpotent \(x\) satisfying the power condition, take the commutator
endomorphism, its rank and a local section from the section hypothesis.
The equation \(xz-zx=0\) is equivalent to \(z\) commuting with \(x\), so
the range condition on \(C\) identifies its image with the kernel.
Apply `framedPatch` with the rescaled Haar measure, the unconjugated chart
identity, this kernel equality and the section. Substitution of the rank
gives the required patch dimension.

For `classicalPatch` use the local field norm, the operator norm on matrices
and, in the unitary case, the norm on the quadratic extension. The results
`evenAction` and `unitaryAction` give the invariance properties, and
`classicalSection` supplies the ranks and local sections for both actions.
