# Reduction of a realized Harris away frame

For a prime-local Harris datum, `awayPrincipalCongruence m` consists of
away similitudes preserving the reference lattice and acting trivially on
its quotient by \(m\). The action uses the frame-operator convention of
`TameOrbit`. The subgroup proof uses additivity of right multiplication
and the fact that differences of congruent lattice vectors lie in
\(m\) times the lattice.

For a realizing abelian scheme at a geometric point, `levelReduction`
evaluates the integral lattice marking on the \(m\)-torsion. Here \(m\) is
positive and prime to \(p\). Evaluation is surjective, and two marked
vectors have equal evaluations exactly when their difference is a
multiple of \(m\) in the source lattice. This gives
`levelReductionEquiv` from the reduced source lattice to the geometric
torsion group.

`levelReduction_eq_iff_orbit` compares compatible rational frames whose
transported lattices coincide, using one realizing abelian scheme and one
identification in the prime-to-\(p\) category. A source similitude
relates the two compatible frames. It preserves the reference lattice
because the transported lattices agree. The finite reductions coincide
exactly when the similitude acts trivially on the source quotient, which
is precisely the condition for equality of the principal congruence
orbits. This is the finite marking step in the proof of Lan,
*Arithmetic Compactifications of PEL-Type Shimura Varieties* (2008),
Proposition 1.4.3.3.

Declarations that involve the reference lattice take an arbitrary `ReferenceLattice` instance on the datum (module `HarrisKottwitzPrimeLocalReferenceLattice`), and the reference lattice is the lattice of that instance. When no other instance is supplied, it is `defaultReferenceLattice`.
