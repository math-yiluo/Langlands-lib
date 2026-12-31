# The six mixed integrals on a rational system of parabolics

This is a step toward comparing the two paths of AGIKMS, Theorem 6.5.1. The purpose is to realize all six integrals within the same family on the Levi of the sorted source, retaining their prescribed initial values.

`Rectangle.RationalSystem` asks that the axes span up to finite index, the system contain all visited flags and every member have a rational presentation with the Levi embedding and split component of the sorted source. The compact orbit mass function must be one on the diagonal and positive off it.

`RationalSystem.cover` follows from contraction of the geometric radical. `RationalSystem.remaining` uses the sorted flag's order map and the diagonal powers of the given frame. Admissibility and finite length pass to the literal Levi point subgroup by its homeomorphism with the rational Levi. Thus `FlagCompact.remaining` gives every missing non-diagonal entry with the prescribed measure and the original twist family.

`rationalSource` uses this result in `mixedSource` along with compactness of the lift in the sense of membership in the chosen compact open subgroup, the six mass and scalar tests, the ratio hypotheses for the factors on the visited flags, and an entire correction nonzero somewhere. `arthurRationalSource` takes the ambient set to be the parabolics with the sorted Levi and uses `ScalarRatio.frame` for the Arthur factors under the chamber distance, continuity and restricted coroot detection hypotheses. These constructions supply the common meromorphic family and initial formulas. Product and imaginary-axis laws are separate inputs to the subsequent comparison.
