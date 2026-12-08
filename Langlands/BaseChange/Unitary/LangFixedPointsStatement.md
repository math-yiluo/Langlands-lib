# Fixed points of completed unramified Frobenius

Write \(\widehat O\) for the completed maximal unramified integer ring
of a nonarchimedean local field \(F\), and \(L\) for its fraction field.
The Frobenius on \(L\) extends the established arithmetic Frobenius on
\(\widehat O\) via localization.

`FixedPointsArithmeticFrobeniusPowStatement` asserts that \(\widehat O\)
is a complete discrete valuation ring and that the elements fixed by
Frobenius itself are the image of the integers of \(F\). For each \(m>0\),
`FrobeniusFixedExtension` asserts that the integer and field fixed points
of the \(m\)-th power are the respective images of a degree \(m\)
unramified Galois extension in the separable closure of \(F\) and its
integers. The embeddings commute with the ground integer map and with
inclusion into the fraction field. The action on the finite extension is
the restriction of arithmetic Frobenius, and its powers exhaust the
Galois group. The fixed invertible matrices are exactly those obtained
from this field by the entrywise embedding.

The fixed-point identification in item U4 of the unitary base change
construction complements the hypotheses on integral stabilizers in
Kottwitz, *Base change for unit elements of Hecke algebras*, Compositio
Math. 60 (1986), printed p. 240. It is the arithmetic statement obtained
from the residue cardinal power action by lifting fixed residues through
successive congruences in the complete unramified integers.
