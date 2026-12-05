# Character twists on finite-length representations and their heads

Let \(G\) be a group and let \(\chi:G\to\mathbf C^\times\). For a representation \(\rho\),
a twisting isomorphism \(A:\chi\otimes\rho\simeq\rho\) satisfies
\(A\rho(g)=\chi(g)^{-1}\rho(g)A\). The forward and inverse identities show that \(A\)
preserves the socle and the kernel of the canonical head. For the socle the proof maps
irreducible subrepresentations to irreducible subrepresentations. For the head kernel it
composes each irreducible quotient map with the twisting equivalence, taking the inverse
character twist on its target. The same identity makes the restrictions and quotient maps
into twisting isomorphisms.

The trace assertions use a locally compact Hausdorff totally disconnected group and
a left-invariant Borel measure finite on compact sets. For an admissible Noetherian semisimple
representation, `twistedDistribution_mem_of_semisimple_characterTwist` takes a finite internal
direct sum of irreducibles and applies the diagonal trace formula. Each diagonal block is a
character-twisted intertwiner. Schur's lemma makes it zero or invertible.
`twistedDistribution_mem_of_finiteLength_characterTwist` takes the socle of each successive
quotient and uses additivity on the corresponding short exact sequence. The induction is on
strict enlargement of the kernel of the quotient map from the original representation.

For an irreducible head, `twistedDistribution_mem_of_irreducibleHead_characterTwist` subtracts
the trace on the head kernel from the trace on the original representation. Transport through
the head equivalence and Schur comparison give the resulting trace, up to scalar, for any
supplied twisting isomorphism on the irreducible quotient.

These are character-twist forms of the exactness and head steps used in the
standard-module trace argument of Henniart–Lemaire (2011), II.5.10 and II.5.13.
The construction uses the finite-rank trace identities in `TwistedCharacter.Exactness`
and the canonical head in `TwistedCharacter.Head`.
