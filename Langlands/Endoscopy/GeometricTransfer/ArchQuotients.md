# Invariant and stable quotients on archimedean points

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.2.4, pp. 34–35 define the quotients by vanishing of orbital integrals.
I.5.2, pp. 120–122, I.5.5, p. 130 and I.5.6, pp. 131–133 concern their
continuous duals and localization. Here the orbital forms are those of
[ArchIntegrals](ArchIntegrals.md), in the given Haar coordinates and with
absolute integrability hypotheses.

## Stabilization

`invariant` and `stableSpace` give the orbital families with the topology
of [ArchTest](ArchTest.md). `I` and `SI` are their quotients by the joint
kernels with the quotient topology. The auxiliary family `upstairs` uses
individual integrals on the extension. The stable sum vanishes whenever all
these integrals do. Consequently `stabilize` descends the projection to `SI`
through the individual quotient. It is continuous by quotient lifting and
surjective because every stable class has a test representative.

For any support set upstairs, `supported_stable_iff` identifies the supported
continuous distributions factoring through this projection. They are exactly
those killing every test with zero stable orbital integrals. Indeed, composing
such a functional with the individual projection and lifting through the
stable quotient gives a continuous functional killing the same tests supported
off the set. Surjectivity gives uniqueness. The reverse implication follows
by evaluating on a zero class.

## Parameter fibers

`invariant_cutoffs` and `stable_cutoffs` obtain the hypotheses of
[ArchLocalization](ArchLocalization.md) for closed subsets of a
finite-dimensional real parameter space. The source parameter must be smooth
and constant along each regular twisted orbit. The target parameter is
continuous downstairs with smooth pullback upstairs. It must be invariant
under downstairs twisted conjugation of projected regular points and agree
on projections of geometrically conjugate regular lifts. In both cases the
regular filter `near` pulls neighborhoods back by the parameter.

For the source, a test zero on the parameter fiber vanishes along the orbit.
The same reasoning applies to each term in the stable sum, since projection
intertwines conjugation. For auxiliary tests the induced torus quotient is
surjective on rational points and its kernel is the central image, by
[AuxiliaryAction](../SimultaneousTransfer/AuxiliaryAction.md). The open
mapping theorem applies to the continuous surjection between the locally
compact second countable groups. Thus [ArchCutoff](ArchCutoff.md) gives
compactness of the projected support and the required multipliers.

Finally `stable_detects` assumes continuity of the stable orbital functions
on regular points and density of a chosen locus there. Inside the preimage
of an open parameter neighborhood, vanishing on that locus extends by
closure to the whole preimage. This argument separates the topological
consequence from density and continuity themselves. Identifying a parameter
fiber with a prescribed semisimple support requires the corresponding
geometric description of the chosen parameter.
