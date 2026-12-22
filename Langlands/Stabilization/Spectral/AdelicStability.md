# Stability for semi-finite representations

`AdelicSpectrum.IsStableSemiFinite` is the vanishing definition in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, volume II,
X.5.5, p. 1213, in the rational chart of `AdelicTwist`. The group is
quasi-split, the action of the origin becomes inner over the algebraic
closure, and the character is trivial. The finite set `V` records the finite
places only. All infinite places are included in `places V`.

## Local stable integrals

At each place the automorphism of the group scheme is base changed to the
completion. `baseChangeCoeffEquiv` identifies rational points of that group
with the local coordinates of an adele. We use the strongly regular points
`Endoscopy.SimultaneousTransfer.Regular` of this twisted group. For each such
point `StableMeasures` supplies a `StableRepresentatives` transversal of the
rational orbits in its geometric class. It also supplies ambient Haar measure,
centralizer Haar measures and compatible left quotient measures. Conjugation
between geometrically conjugate points must transport the centralizer
measures via the indicated isomorphism on rational points.

`orbital` sums `Endoscopy.Transfer.twistedOrbitalIntegral` with trivial
character over this transversal. The convention uses the full stabilizer
and the unnormalized integral. Multiplying the stable sum by a common
nonzero discriminant factor does not change its vanishing. `Null` requires
convergence of each integral as well as vanishing of each stable sum, so
the zero value assigned to a divergent integral cannot witness this condition.
The measure and transversal data are inputs. No existence or change-of-choice
theorem is asserted here.

## Adelic vanishing

`Decomposed` is an equality on adelic group coordinates. The displayed
local factors are multiplied on the support of the omitted units, and the
value is zero off that support. The resulting function must belong to
`D.Test`, which imposes the global smoothness, compact support and compact
finiteness requirements. Unused factors of the family have no effect.
`nullTests` requires a displayed factor satisfying `Null`.

`StableAt` says that a distribution vanishes on these tests.
`IsStableSemiFinite` imposes semi-finiteness and `StableAt` for the trace
at every finite set containing the ramification set. This formulation uses
test functions before passage to the invariant quotient.
