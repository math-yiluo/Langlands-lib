# Integral systems from root volumes

Let $S$ be the common source of the compact labels and let $\sigma$ be an
irreducible unitary Hilbert representation of its zero Levi. Fix bases of the
restricted root spaces of $S$ and a nonzero scale $r\in\mathbb R_{\geq 0}$.
For labels $i,j$ use the lift $w=j i^{-1}$, transporting $\sigma$ by $i$.

`RootBases.continuation` applies `WeylLift.unnormalized` to the exponential
quotient measure `RootBases.quotient`. The representation transported by $i$
is still irreducible and unitary. The measure is finite on compact sets and
satisfies the radical and Levi change-of-variables laws by
`ArchimedeanRootMeasures`. The resulting family agrees with the integral on
the initial convergence region by `Continuation.family_fromIntegral`.

`RatioMultiplier` specifies a meromorphic scalar for each ordered pair on
the split dual at its source label. `RootBases.integral` pairs this scalar with
the preceding continuation, keeping their regular domains separate.

`RootBases.integralSystem` supplies the hypotheses of `IntegralSystem` given
three additional facts. The scalar must equal one for labels in the same
chamber and multiply along length-additive triples with transport of the
parameter. Each equality suffices on a nonempty open set. Across adjacent
chambers with identity representatives the two directions must admit
normalizations with the stated inverse relation at imaginary twists.
The proof uses admissibility of irreducible unitary representations at
each label. Equal chambers have empty inversion set, hence unit mass.
Betweenness gives no cancellation, so `RootBases.productChart` supplies
exact compatibility of all three measures. These constructions are derived
from the integral continuation and gallery results. They do not identify
the scalars or prove the wall relation for a specific normalization.
