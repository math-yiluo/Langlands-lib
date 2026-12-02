# Finiteness and continuity of the action on the finite nearby stalks

The module proves `Langlands.Henniart.Laumon.FiniteNearbyStalkActionStatement` as
`Langlands.Henniart.Laumon.finiteNearbyStalkAction`. Let `k` be a finite field and
let `f : X ⟶ Spec (endRing k)` be locally of finite type and quasi-compact. Let `T`
be a finite discrete commutative ring in which `ringChar k` is a unit and let `B` be a
bounded constructible complex of sheaves of `T`-modules on `X`. At the lift of any
rational point of the special fibre, the nearby stalk cohomology of `B` is finite
in every degree. The arithmetic Galois action on each cohomology module is continuous
for the discrete topology.

The proof applies `finiteNearbyStalkActionReduction` to `strictChartNearbyConstructible`.
The latter transports bounded constructibility from the complete trait to the strict chart
using finite-coefficient trait change and the generic-fibre comparison. The former uses
finite stalk sections to obtain finiteness, the Galois tower to obtain an open inertia kernel,
and the procyclic quotient by inertia to prove openness of the full kernel.
[Bounded constructibility](StrictChartNearbyConstructibleProof.md) ·
[Stalk reduction](FiniteNearbyStalkReductionProof.md)
