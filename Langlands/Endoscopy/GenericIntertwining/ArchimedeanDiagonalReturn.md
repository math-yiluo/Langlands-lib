# The return test for a diagonal Levi

AGIKMS v3, Theorem 1.8.1, p. 27, uses equivalence of the Weyl
translate of the inducing representation to the original representation
or, for the twisted linear group, to its pullback by the pinned twist.
`HasDiagonalCharacters.returns_iff` calculates `FlagPair.Returns` in the
complete linear flag case, assuming irreducibility, unitarity and a full
diagonal character presentation. The Weyl lift must have representative
`titsLift K p`. The test `CharacterReturn` takes the disjunction of

* \(\chi_i(x)=\chi_{p(i)}(x)\) for all \(i,x\), and
* existence of an involutive real algebra automorphism \(\sigma\) of
  the field such that for all \(i,x\),
  \[
  \chi_i(\sigma(x^{-1}))=\chi_{\operatorname{rev}(p(i))}(x).
  \]

Here reversal sends \(j\) to \(n-1-j\) in zero-based indexing. The
separate ordinary and twisted equivalences in the proof use the same
`HasDiagonalCharacters.equivalent_iff`, so a fixed twist can also be
tested individually. The argument concerns the full characters,
including their radial parts.

For the proof, every Levi element is diagonal. Reading the diagonal of
its product with its inverse gives units representing its entries.
Commuting a diagonal through a signed monomial matrix permutes its
entries by \(p\), since the signs commute with the entries. The twisted
pullback first applies the pinned involution, reversing the entries
and applying \(x\mapsto\sigma(x^{-1})\). Composing on the right by
this involution converts the twisted equivalence of the source into
an equivalence with the original representation.

The scalar representation criterion `equivalent_iff_flagCharacter`
then compares two products of characters. Evaluating on tuples supported
at one index gives the individual equalities. Conversely, reindexing
the product proves equality on every tuple, hence on the entire Levi.
