# Measured slice at one rational class

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.7.7, p. 408 after (4), isolate the distinguished rational
class when lifting through invariant descent. Vol. 2, VII.9.7, p. 932,
uses this step for the first test near the identity. `NonstandardSliceStatement`
is a sufficient criterion derived from the local submersion argument. It
separates the analytic hypotheses on raw tests from the construction of
maps and a separating operator on orbital quotients.

Fix local pins, the two Haar measures, the measured correspondence `D`,
parameters `p,q` and a label `b` in a set of rational classes. The kernels
are those of [local lifting](NonstandardLocalLift.md). Rows are tested at
a common parameter value tending to zero, uniformly over all rows with
that value. To apply this to the whole regular correspondence one needs
common parameters. At `b`, `Slice.row` gives the auxiliary orbital forms
for the **individual** rational Lie integrals, in the normalization of
VI.5.6 (4)–(5), vol. 2, pp. 698–699. At the other labels `Slice.other`
gives the forms for the **stable sums**. Both are finite combinations of
auxiliary orbital integrals, with changes of measure included in their
coefficients. The entries of `other` at `b` are unused. `Representable`
asks that each such system on a raw auxiliary test have a Lie test
representative near zero. It makes no choice of a linear lift.

`Patch` describes the input from the conjugation submersion. Its domain
contains every sufficiently small fibre of `p`. The direction variable
has a measure and a bump of integral one. The allowed functions include
the products of this bump with tests supported in the domain. The map
`project` is intended to send a direction and a Lie point to the conjugate
of the local exponential translate of the distinguished element. The
pushforward is supported in the image of the support. Integration in the
direction variable represents its rational rows, with any Jacobian already
included in the pushforward convention. For each other label the auxiliary
orbits occurring with nonzero coefficient avoid the projected patch near
zero. This last support condition and the orbital support law concern
points of the auxiliary space, before forming any quotient.

The conclusion constructs the invariant descent `d` and stable branch maps
`τ` on the auxiliary quotient and specifies them on all these representatives.
The distinguished branch is stabilization of `d`. Every invariant germ is
reached by a pushed test whose other stable branch germs vanish. A single
linear idempotent on the auxiliary quotient preserves `d` and kills the other
branches. This implies separation for the local lifting criterion. The
statement assumes the analytic data above. It does not identify the component
group, choose a global occurrence or assert a pointwise extension on a group.
