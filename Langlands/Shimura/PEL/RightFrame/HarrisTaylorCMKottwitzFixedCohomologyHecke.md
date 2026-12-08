# Compact open fixed vectors and Hecke traces in relative cohomology

`fixedLevelHeckeCoefficient` regards the finite coset Hecke action on the
fixed coefficient space as an intertwiner for the compact group and Lie
actions. The trace comparison assumes that the Lie algebra and the auxiliary
tensor coefficient are finite-dimensional and the commuting action on the
ambient coefficient space is smooth.

The inclusion of the fixed coefficient space induces an injection on relative
cohomology by `fixedLevelLeg_injective`. Each cochain has finitely many values
on an exterior-power basis. A common open stabilizer of these values fixes
the cocycle. Averaging over the compact open level lifts a fixed cohomology
class to a fixed cocycle. Its values lift to the fixed coefficient space
tensored with the auxiliary coefficient and give a fixed-level cohomology
class.

The resulting equivalence commutes with the Hecke action since both actions
use the same finite coset sum. Conjugation by the equivalence gives
`trace_heckeAct_fixed_tensorCohomology`, an equality of Mathlib's
`LinearMap.trace` values. They are the ordinary traces when the isomorphic
cohomology spaces are finite-dimensional and are zero by definition in
infinite dimension.
