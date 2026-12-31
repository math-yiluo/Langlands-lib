# Individual bounds and the regular coefficient of a packet member

This is a derived criterion for the regular coefficient calculation in
AGIKMS, Appendix D.3, p. 184. It applies on a connected packet model
without a choice of indexing by occurrences in induced representations.

Fix a subgroup \(U\) and character \(\chi\) of \(U\). For a representation
\(\rho\), `WhittakerSource` permits any of the following inputs.

* The group is nonarchimedean, the subgroup is closed and the character
  is continuous. Assume `RelevantCosets` for the measure and character.
  This asks for a measure-preserving anti-involution preserving the
  character on the subgroup and carrying each relevant element back
  to its double coset by multipliers with character product one.
* The underlying group is commutative.
* The group is nonarchimedean and a nonzero intertwiner maps
  \(\operatorname{Ind}_P^G(\sigma\circ q)\), with the given smooth
  normalization character, to \(\rho\). Require \(P\ne G\), a homomorphism
  \(q:P\to L\), a subgroup \(N\) of \(L\) and its character \(\xi\).
  Assume `InducedWhittaker.Cells`, including closedness, compactness
  modulo \(P\), the compact subgroup limit condition on \(U\), openness
  of the kernel of \(\chi\) and the Bruhat heredity geometry. Require
  \(\sigma\circ q\) smooth and the \((N,\xi)\)-functional space of
  \(\sigma\) to have complex finrank one whenever nontrivial.

`PacketOrbitStatement` takes a germ model of a family of irreducible
admissible representations over a nonarchimedean local field of
characteristic zero, with a continuous action on the Lie space and
regular two-sided Haar measure on the group. Assume `OrbitFiber` for
the given invariant map. This specifies the zero fibre by its regular
and lower orbits, with the regular orbits relatively open, the required
separation of representatives and quotient orbital distributions.

Then the model has `InvariantFiber`, `Orbital` and invariant regular
orbital distributions. For any regular index \(a\), assume
`WhittakerLattices` at its point and `WhittakerSource` for each member
with the same \(U,\chi\). Then `AtOrbit` holds, including the memberwise
bound on Whittaker functionals, and the coefficient at \(a\) is one
for every generic member and zero for every other member. The statement
does not prescribe how many members are generic or supply the
intertwiners, the relevant coset criterion or the lattices.
