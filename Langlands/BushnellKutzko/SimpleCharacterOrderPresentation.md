# Simple characters under a change of lattice chain

`LatticeChain.stabilizer_eq_of_order_eq` from `SimpleCharacterCore` rewrites both chain stabilizers
as the normalizers of their zeroth unit groups in the ambient group
of \(F\)-linear automorphisms, using `normalizer`. Equal orders give
equal unit filtrations by `LatticeChain.unitFiltration_eq_of_order_eq`,
so the zeroth unit groups and their normalizers agree. Equality of
the orders also identifies the endomorphism filtrations. The recursive
simple-stratum lattices and the `H` groups computed from a fixed tail
therefore agree for the two chains.

`exists_simpleCharacter_of_order_eq` changes the chain argument of
`simpleCharacters` with the hereditary order, stratum level and tail
fixed. It transports the monoid homomorphism through the equality of
its domain subgroups and proves equality of the actual `CharacterPair`s.
Induction on the tail verifies membership in `simpleCharacters`.
The minimal clause uses equality of the unit filtrations and the
unchanged determinant condition. The recursive clauses use equality
of the critical depths and the relative order normalizers, together
with transport of `characterAgreesOn` through equal character pairs.

This is a presentation-independence consequence of the recursive
simple-character definition of Bushnell–Kutzko, *The admissible dual of
GL(N) via compact open subgroups* (1993), §3.2.
