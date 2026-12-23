# Multiplicity one from the total regular coefficient

`PacketMultiplicityStatement` is an internal reduction for the generic
packet question of AGIKMS, Appendix D.1. It applies to the finite family
itself, including the case of one member. It does not assert that the
family is the packet of any parameter.

Work over a nonarchimedean local field of characteristic zero. Use a
totally disconnected locally compact Hausdorff group with a regular
right invariant Haar measure and a finite family of admissible
representations. Take a `GermModel` for their local expansions with a
continuous group action on the expansion space. Assume `OrbitFiber`
for a finite tuple of invariants. In particular this includes quotient
orbital measures, the separation of the indexed regular orbits and
their relative openness in the fiber. Fix a regular index \(a\), a
subgroup \(U\) and a character \(\chi\). Require `WhittakerLattices`
for its representative and measure, including the compact approximation,
stability, cell normalization and test compatibility conditions.

Each regular coefficient \(c_i(a)\) then lies in the image of
\(\mathbb N\) in \(\mathbb C\). If
\[
  \left|\sum_i c_i(a)\right|=1,
\]
then the model satisfies `AtOrbit` for these data. In particular any
nonzero Whittaker functional on a member spans its space of such
functionals. Each coefficient is the indicator that this space is
nonzero and exactly one member has nonzero space.

The total norm is a separate hypothesis for the uniqueness implication.
It can be tested on a sum of characters without first assuming individual
multiplicity one. The component group pairing is outside this assertion.
