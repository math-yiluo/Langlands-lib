# Sources for the split and restricted GL twists

`PrincipalCuts.InvolutiveGroup α` records connected reductivity of the
ambient group scheme and involutivity of the action of $\alpha$ on
rational sections. `SplitGL.group` proves this for the pinned split twist
using reductivity of GL and `SplitGL.involutive`. `RestrictedGL.group`
proves it for the pinned restricted twist over a finite separable field
extension with a coefficient involution. Restriction of scalars preserves
connected reductivity under these hypotheses. The identity on rational
sections follows by applying `rationalMatrix_twist` twice and using
involutivity of `glTwist`.

Over a nonarchimedean local field, these properties imply the geometric
outer order condition of `SimultaneousTransfer.Source`. Smoothness,
affineness and connectedness give density of rational sections by
`hasDenseRationalPoints_of_localField`. Smoothness gives a reduced source,
and the target is separated by affineness. Hence `hom_ext_of_denseRationalPoints`
identifies the square of the scheme map with the identity. After base
change to an algebraic closure the second power is still the identity,
which equals the inner automorphism given by the identity section.

`OrbitalMeasures α dg` specifies a centralizer model for each strongly
regular point and the measures on both the neutral and full centralizers
and their left quotients for the given ambient measure $dg$. It includes
the `Components` compatibility, with counting measure on the finite
intermediate quotient. `neutral_le` obtains the inclusion of the neutral
points into the full stabilizer from the represented fixed subgroup via
`schemeCentralizer`.

For Haar $dg$, `InvolutiveGroup.source` uses these choices and the
trivial character to construct a source, with the geometric outer order
proved above. Existence of compatible orbit measures, convergence and
transfer factors are separate from this construction.
