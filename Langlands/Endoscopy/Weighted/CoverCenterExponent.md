# Bounding the exponent of a semisimple centre

`IntegralIsogeny.center_exponent` shows that over a separably closed field, if a prime exceeds the Lie dimension of a semisimple group, the scheme-theoretic centre is killed by an integer prime to it. This follows from the Library's split root datum, root space dimensions and description of the roots on the centre.

Use the Weyl group order as the integer. Its action on roots is faithful by `Ngo.weylGroupToPerm_injective`. The number of roots is at most the Lie dimension by the dimension formula for a split maximal torus. Hence the Weyl group order divides a factorial prime to the specified prime.

For the exponent, each Weyl element acts trivially modulo the root lattice, by induction on products of reflections. Summing over the Weyl group acts as multiplication by the group order on this quotient. On the character lattice the sum kills every root, since its reflection negates it, and the character lattice is torsion free. The root lattice has finite index by semisimplicity, so the sum vanishes on the whole lattice. Thus multiplication by the group order carries every character into the root lattice.

The scheme-theoretic centre is contained in the maximal torus by the centralizer theorem. Evaluate its universal point there. Each root takes value one by `pointCharacters_root_eq_one_of_isCentral`. The lattice argument and separation by characters show that the prescribed power of this point is one. Pullback gives the assertion over every test scheme.
