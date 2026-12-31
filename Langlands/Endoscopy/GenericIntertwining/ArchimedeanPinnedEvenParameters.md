# Pinned changes of even orthogonal Levi parameters

For the widened even orthogonal Levi charts of `evenLeviEquiv`, a
signed permutation can change the sign of the last residual axis. On
the group this acts through the reflection automorphism of the residual
special orthogonal group. The comparison here implements that part of
the Levi changes in AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, §1.7, with the tempered factors of §2.5.

`epsilonZero` restricts the reflection to a topological automorphism of
the zero group, using the continuous character description of the zero
group. `epsilon_tempered` proves preservation of irreducibility, unitarity
and temperedness. Surjectivity preserves irreducibility and conjugation
by the compact middle reflection in the full group preserves the maximal
compact subgroup of the special group. Thus the two compact orbits of
a vector agree and finiteness of their spans agrees. For any Haar measure
on the zero group the proof uses the original coefficient estimates for
its pushforward along `epsilonZero` and pulls the estimates back.

`RealLevi.IsEvenLeviParameter.pinned` and
`ComplexClassical.IsEvenLeviParameter.pinned` apply to a unitary source
with an identified Levi parameter and a continuous pullback satisfying
`PinnedBlocks.PullsBack` with `Even.ArchChart.residual`. This is the
group identity in `evenTits_pullsBack`. They use the independent residual
reflection law `ReflectionStatement` over the reals or
`EvenReflectionStatement` over the complex numbers. The target action
is the indicated pullback multiplied by the target GL determinant powers
with imaginary exponents. The conclusion includes a bounded parameter
of this action and the two assembly formulas.

The proof identifies the residual ranks by equality. For zero residual
sign it keeps the residual parameter, and for nonzero sign it uses
`epsilonTwist_parameter` or `IsEvenParameter.epsilonTwist` and the
preceding temperedness result. In both cases the residual action is a
pullback on the original Hilbert space. `permuteReal` or `permuteComplex`
then gives the signed, twisted GL factors with their Weil parameters.
`pinned_model` transfers this Hilbert realization to the actual pullback
without changing its factors. The conclusion reassembles those factors
with `realEvenAssembly` or `evenLeviWeil`.
