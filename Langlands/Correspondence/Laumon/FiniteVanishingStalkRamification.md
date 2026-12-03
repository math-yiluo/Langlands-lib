# Finite-level vanishing stalk continuity from the arithmetic action

`finiteNearbyVanishingStalkActionFromMaps` proves
[`FiniteNearbyVanishingStalkActionFromMapsStatement`](FiniteVanishingStalkRamificationStatement.md).
The premise `VanishingCyclesMapsStatement` supplies functorial, equivariant
and coefficient-compatible maps over the separable generic closure.
The conclusion is `FiniteNearbyVanishingStalkActionStatement` in the same
universe. It applies to a finite field \(k\) and a locally finite-type,
quasi-compact chart over `endRing k`. For a bounded constructible complex
with finite discrete commutative coefficients in which \(\operatorname{char} k\)
is invertible, the nearby stalk cohomology at a lifted
rational point is finite in every degree, with continuous Galois action.
There is a compatible system on the vanishing cycles with the same
finiteness and continuity at all these levels.

## Finiteness and choice of system

The nearby part is `finiteNearbyStalkAction`. For the vanishing part,
`VanishingCyclesMaps.exists_isSystem_act_eq` completes the input maps to
a system using the separable-to-algebraic generic-fibre comparison and
retains the input action. `strictChartNearbyConstructible` supplies the
bounded constructibility of the nearby cycles.
`finite_vanishingStalkCohomology` uses bounded constructibility of the
first two vertices of the specialization triangle and closure under
distinguished triangles to give bounded constructibility of its third
vertex. Pullback to the separably closed point and the finite
coefficient-sections result give finiteness of the stalk.

## A bound on the order of the inertia action

Fix the finite discrete commutative coefficient ring \(T\) in which
\(p=\operatorname{char} k\) is a unit, the bounded constructible input,
the rational point and the degree \(n\). The characteristic
\(m=\operatorname{char} T\) is positive and prime to \(p\).
`exists_forall_homology_strictChart_galoisLayerAction_eq_id` gives a finite
Galois layer such that its fixing subgroup acts trivially on the \(n\)-th
cohomology of the nearby cycles for the inertia action. By
`exists_finset_forall_inertiaGalois_eq`, one can adjoin finitely many
elements over the end field to find an open fixing subgroup \(U\) of the
whole Galois group that gives this triviality on \(U\cap I\), with \(I\)
the inertia group.

For \(\sigma\in U\cap I\), `pow_normalized_vanishingAction_eq_one` uses
the specialization triangle. Inertia acts trivially on the special
pullback, and the nearby action is trivial in degree \(n\) on this
subgroup, so \(d=\rho(\sigma)-1\) has square zero on \(H^n(\Phi)\).
`ringChar_nsmul_id_mod` uses `modLinear` and the constant coefficient
homomorphism to show that \(m\) kills this module object. Thus
\(\rho(\sigma)^m=1\) on \(H^n(\Phi)\).

`pow_homology_rationalVanishingAction_eq_one` transfers the bound to the
arithmetic action on the stalk. If a map of complexes induces the identity
on its cohomology sheaf in degree \(n\), exactness of point pullback and the
finite-coefficient calculation of sections on the separably closed point
give the identity on the stalk in that degree. The transfer applies this
fact to the \(m\)-th power of the normalized map of complexes, using
`Functor.mapEnd` for both cohomology functors.

## From the power bound to continuity

`PointStalkGalois` gives the unit and multiplication laws for the action
on stalk cohomology. `exists_isOpen_subgroup_forall_mul_powers_endInertia`
gives an open subgroup \(V\) of the whole group such that elements of
\(V\cap I\) factor as two \(m\)-th powers from \(U\cap I\). By the action
laws and the power bound, \(V\cap I\) acts trivially. The stalk is finite
and the residue quotient is procyclic, so
`isDiscreteContinuousAction_of_isOpen_subgroup` gives continuity for
the action of the whole Galois group on the discrete stalk. This proves
`isFiniteVanishingStalkContinuous_of_ramification` for equivariant maps
under the nearby bounded-constructibility hypothesis.

The triangle is the specialization triangle of SGA 7 XIII, (1.4.2.2).
The nearby constructibility and inertia inputs use weil-conjectures at
commit `a25955cde4f85f67bef3149a6efc3efe20c22132` through
`StrictChartNearbyConstructibleProof` and `NearbyStalkInertia`.
