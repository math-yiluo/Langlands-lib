# Weighted cancellation on a shifted chart

This module applies the compact character criterion to the common quotient
measures in the ramified case of Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §5.4, p. 155. The setting is a pinned alignment on a shifted
chart with an `AdjointSquare` on the integral models. The root input is
`NeutralRoots`, supplied for example by `DiagramForwardEllipticFace.neutralRoots`
from the induced barred lift and the initial ambient root bijection.

`detected` uses a presentation of the shifted class and the compact volume
normalizations at one twist. Absolute inertia acting nontrivially on the
barred pinning yields a compact point whose character value differs from one.
`ofPinnedChart` and `transforms` give a permutation compatible with the
ambient action, transforming the Lie factors and every twist's coefficients
and preserving the weighted totals. The Lie factors are nonzero, so the
permutation has no fixed points.

`Transformation.weighted_sum` allows any additional function of the rational
index which is invariant under this permutation. Reindexing the sum shows
that multiplication by the nontrivial character value fixes it, which forces
it to vanish. `vanishes` uses the constant function one and the common sum
formulas of `IntegralFamily` to establish `Vanishes`. This includes the sum
of Lie factors times the weighted totals, each twist contribution after
clearing the component orders, and the transfer under the regular comparison.
`vanishes_at_stage` constructs the integral coordinates from a split stage
of the pinned adjoint torus contained in the chart's field.
