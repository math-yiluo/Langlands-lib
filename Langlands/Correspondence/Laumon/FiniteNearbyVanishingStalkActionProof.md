# Finite-level stalks of the nearby and vanishing cycles of strict charts

`finiteNearbyVanishingStalkAction` proves
`FiniteNearbyVanishingStalkActionStatement` of
[`NearbyCycleContinuity`](NearbyCycleContinuity.md) in universe `u`.
The statement concerns a finite field \(k\) and a chart over `endRing k` that is
locally of finite type and quasi-compact. For every finite discrete commutative
coefficient ring \(T\) in which \(\operatorname{char} k\) is invertible, every
bounded constructible complex, every lifted rational point and every degree, the
nearby stalk cohomology is finite with continuous action of the whole Galois
group. There is a compatible system of maps on the vanishing cycles
(`VanishingCyclesMaps.IsSystem`), the same for all these coefficient rings and
inputs, whose action gives the same finiteness and continuity on the vanishing
stalks. This is the finite-level part of SGA 7 XIII, 1.3.2 and 2.1.1, with the
constructibility of SGA 4½, Th. finitude 3.2.

## Proof

The proof is one application.
[`finiteNearbyVanishingStalkActionFromMaps`](FiniteVanishingStalkRamification.md)
proves `FiniteNearbyVanishingStalkActionFromMapsStatement`: the statement
`VanishingCyclesMapsStatement` implies the target in the same universe.
[`vanishingCyclesMaps`](VanishingCyclesMapsProof.md) proves
`VanishingCyclesMapsStatement`: every strict chart has maps on its vanishing
cycles that are functorial, equivariant for the arithmetic action and compatible
with coefficient comparisons.

The reduction proves the nearby part with `finiteNearbyStalkAction`. For the
vanishing part, `VanishingCyclesMaps.exists_isSystem_act_eq` completes the
supplied maps to a system by a generic-fibre comparison and keeps their action.
On an open subgroup of inertia, each element acts on the \(n\)-th vanishing
cohomology with order dividing \(\operatorname{char} T\), by exactness of the
specialization triangle of SGA 7 XIII, (1.4.2.2). The wild and tame inertia
power lemmas and the procyclic residue quotient then give continuity on the
finite stalk.
