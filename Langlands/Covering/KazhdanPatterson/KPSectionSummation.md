# Absolutely summable combinations of fixed-level sections

`IsKPBoundedSectionFamily` requires that the sections share a neighborhood of
right invariance in the finite adelic direction. It also requires a uniform
bound on each archimedean enveloping derivative over each compact subset of
the cover. The bound can depend on the derivative and the compact subset.
The derivative of the enveloping-algebra unit gives the corresponding bound
on the section values.

`kpSummableSectionMap` sends a family of complex coefficients in \(\ell^1\) to
the pointwise sum of the weighted sections. For each derivative and compact
set the summands are bounded by the coefficient norms times the corresponding
uniform bound. This gives locally uniform convergence for the section values,
and `archimedeanSmooth_tsum_envelopingDerivative` gives archimedean smoothness.
Termwise equalities preserve the common right invariance, the Borel
transformation law, and the rational-torus invariance. Absolute summability
gives linearity. Evaluation at a cover element \(g\) is continuous on
\(\ell^1\) by the bound on the compact singleton \(\{g\}\).

`norm_kpNormalizedFlatValue_le_of_boundedSectionFamily` applies this map to
normalized evaluation at a fixed Weyl element and cover element. Its premises
include the covolume-one Haar measure, inducing character and exponent, and
the ordered root characters, with reciprocal characters for opposite roots
and completed \(L\)-functions. The local seminorm bound from
`KPNormalizedFlatEvaluation` gives a continuous seminorm on the coefficient
space that controls the evaluation near the chosen parameter in the strip.
The norm bounds that seminorm up to a constant. The coefficient vector
supported at a single index with coefficient one has norm one and maps to the
section at that index. Evaluating the seminorm bound on these vectors yields
one constant for the entire section family throughout a neighborhood in the
strip.
