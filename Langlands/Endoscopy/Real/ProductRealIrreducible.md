# Irreducible rows in the discrete real product

`rowAction c l` is the complex column representation of the real Weil group
for the matrix representative `rowRep c l`. These are the rows used to
assemble the standard parameter. This module derives their representation
theoretic properties directly from the prescribed matrices and discreteness
conditions in `ProductGlobalization`.

For each permitted weight the action is irreducible. The assertion on a
line follows by rescaling any nonzero vector. For an angular plane of
positive weight $l$, choose $z$ a primitive root of unity of order $3l$.
The two diagonal entries $a=z^l$ and $b=z^{-l}$ differ since $3l$ does
not divide $2l$. In a nonzero subrepresentation choose a vector $u$
with nonzero first component, applying the Weil element $j$ if necessary.
Subtracting $bu$ from the translate by $z$ isolates a nonzero multiple of
the first coordinate vector. Its translate by $j$ generates the second
coordinate line. The two lines span the subrepresentation's entire ambient
space. This proves `RealPlane.angular_irreducible` and covers both plane
kinds in `rowAction_irreducible`.

`Discrete.rowAction_distinct` uses all row indices, including the lines.
An equivalence of two actions forces equality of dimensions and supplies
a conjugating matrix for the two representatives. Their blocks with
trivial Arthur factor are therefore equal. The weight recovery lemma
`realBlockOf_inj` identifies the two kinds and weights, and
`realSum_nodup_iff` together with the discrete weight model identifies
the indices. Thus different indices have inequivalent representations.
