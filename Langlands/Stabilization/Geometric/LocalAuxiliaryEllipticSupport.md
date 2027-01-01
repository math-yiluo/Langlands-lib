# Elliptic support on an auxiliary extension

In §3 of James Arthur, *A stable trace formula III. Proof of the main
theorems*, pp. 28–30, Proposition 3.1(b′) takes values in the cuspidal
part of the almost compact stable orbital space of an auxiliary extension.
The proof on p. 38 tests this condition on elements induced from proper
Levi subgroups. This module gives a criterion for that vanishing and
explains how it passes between auxiliary extensions.

For an auxiliary height `H` on `Y`, `H.ellipticSupport` consists of the
classes whose compact component at every height lies in `Y.elliptic`
from `StableEllipticKernel`. Equivalently, every regular point upstairs
with nonzero evaluation projects to an elliptic point downstairs. The
projection need not be regular. Indeed, `H.eval_slice` identifies the
evaluation on the matching component with the full value and makes it
zero on each other component.

In characteristic zero, assume the stable descent laws. If `Y.Covers A D`
holds, the chosen family of target Levis accounts up to rational conjugacy
for the noncentral cocharacters fixed by an adjoint action downstairs.
`cuspidal_le_ellipticSupport` applies `Covers.le_elliptic` with Levi
semisimple descent to each component. If all the downstairs Levis in
the family are proper, `restrict_elliptic` gives the reverse inclusion,
proving `cuspidal_eq_ellipticSupport`.

For a single target Levi proper downstairs, `restrict_zero_of_dense`
needs the ellipticity condition only on a dense subset of the regular
space upstairs. Following the compact argument in `EllipticTransition`,
suppose a restriction has nonzero evaluation. Near the corresponding
ambient point the component evaluation stays constant. The conjugates
of the Levi image also contain a neighbourhood there. A point of the
dense set in both neighbourhoods has nonzero full value by `eval_slice`.
Its projection is elliptic but conjugate to a point of the proper Levi,
a contradiction. Stable separation then gives zero restriction.

`restrict_zero_of_change` applies this result to the dense set of points
admitting a paired point on another extension. It assumes the weighted
equality of the two full evaluations on paired points. The weight is a
unit, so elliptic support on the other extension implies ellipticity on
this dense set by the downstairs isomorphism. The two height groups can
be different.

Finally, `FullCentre.Inclusion.ellipticSupport_inducedCharacter` applies
`restrict_zero_iff` from `LocalAuxiliaryCharacterInduction` to the
vanishing of all component restrictions. For every proper downstairs
Levi equipped with the stated inclusion, restriction parameters, full
height charts, surjectivity, local constancy and compact fibre hypotheses,
the full central character class vanishes on all the resulting induced
arguments. This application is independent of the choice of a cover.

In `ellipticSupport_inducedCharacter` each of the two pairs of charts
satisfies `HeightComparison`. This is the finite comparison used in
passing to the full central character on the two groups.
