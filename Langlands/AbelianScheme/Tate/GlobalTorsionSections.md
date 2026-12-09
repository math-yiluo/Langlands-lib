# Finite torsion sections and their geometric values

On a connected locally Noetherian scheme, restriction to any geometric point identifies global sections of the invertible torsion of an abelian scheme with the subgroup of the geometric torsion fixed by monodromy. The equivalence `levelSectionsEquiv` sends a section to its value and has an additive inverse.

The proof applies `testHomFixedFiberEquiv` to the finite étale multiplication kernel and to the identity map of the base. The kernel point equivalences convert its evaluation formula to restriction of actual Tate level sections. The identity induces the identity on the fundamental group, and the geometric action on the kernel is the finite Tate monodromy action. This gives both injectivity and descent of fixed elements and yields the additive equivalence.

The theorem `levelRestrict_alongPath` identifies the value of a global section at the target of any finite étale path with the transport of its value at the source. It uses naturality at the morphism from the terminal cover to the multiplication kernel that corresponds to the section.
