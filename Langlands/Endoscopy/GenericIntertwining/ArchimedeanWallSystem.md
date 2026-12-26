# From unnormalized line tests to an integral system

Let $D$ be a `RootSpectrum` for the common source $S$ of the compact
labels. `TraceAxes` means that the axis of each oriented ray $\alpha$ is
trace-dual to a nonzero real multiple of $\alpha$. This permits the scale
and sign to be chosen with the grades. `WallTests` requires the two
unnormalized integral families to satisfy `Wall.HasLineTests` for the
prescribed spectrum and common root volumes on each adjacent chamber
pair represented by one. The tests include a common line and product
tests in both orders.

`RootSpectrum.system_of_tests` assumes these two conditions, Cartan-paired
root bases, a nonzero real coordinate scale, and irreducible unitary
inducing data. It gives `IntegralSystem` for the graded ratio integrals.
Consequently `IntegralSystem.normalization` and the product, identity and
inverse results of `ArchimedeanIntegralSystem` apply. The proof is a
reduction to the unnormalized tests. It does not establish those tests
for particular representations.

A direction lost in a crossing is represented by an actual inverted
root. Indeed, transport a root on that ray to the source label. Its value
at the target is nonpositive by the loss of the direction and is nonzero
by regularity. The transported trace-dual form spans every inversion by
`inversions_of_cross`. The nonempty inversion set therefore allows
`Wall.exists_refinements` to realize the two chambers by opposite inner
parabolics with the required split direction.

The transported inducing data are unitary and admissible.
`RootBases.normalize_of_tests` applies to the resulting inner chart.
`RootSpectrum.reversible` transports the reverse measure along the equality
of the inverse lift and the reverse ratio, identifies the two scalar
functions by `scalar_cross`, and uses `RatioIntegral.reversible_of_wall`
to recover the inverse relation in the common parameter. The remaining
gallery conditions follow from `RootSpectrum.integralSystem`.
