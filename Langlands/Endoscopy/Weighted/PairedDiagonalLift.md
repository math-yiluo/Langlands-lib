# One finite extension for both generic representatives

`PairedCut.JointLift` uses the function fields of the quotient and cover of
the diagonal pencil, a `FiniteLift` for the first Levi, and a `Partner` of
its generic corrected action. In particular both vectors live over the same
finite Galois extension of the quotient function field. Only the first vector
is required to map to the specified diagonal section under the first chart.

For a section satisfying the jet conditions in characteristic $p$,
`JointLift.nonempty` first chooses the fraction fields and obtains a finite
lift by `finiteLift_nonempty`. The assumptions are compatibility of the
lattices at $p$ and invertibility of the first Weyl order. The latter passes
to the residue field, and the finite extension has characteristic $p$ via
its constants. `partner_nonempty` therefore applies there. The Galois group
order is invertible in the residue field by the first lift's degree bound.

`Partner.action_eq_one` proves equality of the two action kernels. Indeed the
rational actions are conjugate, and the integral character groups inject into
their rationalizations. Consequently the second action, like the first, is
faithful on the subgroup fixing the cover field.

## Restriction at the retained branch

`localSecond` uses the same extension of the local embedding as the first
vector. The character graph is preserved by the embedding. `localSecondAction`
restricts the global action using the decomposition homomorphism and its
compatibility with the projection to the original finite group.

In `local_orbits`, assume the section represents the first parameter and
that the two parameters have paired representatives. `localVector_orbit`
identifies the first local orbit. A Levi Weyl transformation takes its vector
to the given first representative. Apply its Weyl partner to the second
local vector. Uniqueness on the character graph identifies the resulting
vector with the prescribed second representative, proving the orbit identity.

## Fixed torus equations

Given Levi directions and an invariant frame, `relations₁` and `relations₂`
use the corrected coinvariant subgroups as the equations in the two center
presentations of the full paired interval. The bottom is the specified Levi
pair. The generic projection is onto and the elliptic element for the first
lift remains elliptic for the second by `Partner.elliptic`, using lattice
compatibility at $p$. Transporting the frame by the real pushforward gives
the second finite-index proof from `finite_coinvariants`.
