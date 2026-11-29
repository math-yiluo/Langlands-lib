# Signed type A Weyl representatives and reduced words

In the Banks–Levy–Sepanski convention, the simple Weyl matrix for adjacent
positions \(i,i+1\) has its nonzero entries equal to \(1\) except for the
entry in row \(i\), column \(i+1\), which is \(-1\).
For a permutation \(w\), `weylColumnSign w j` is
\((-1)^{|\{a<j:w(j)<w(a)\}|}\). Thus its signed permutation matrix has
that entry in row \(w(j)\), column \(j\).

Left multiplication by an adjacent swap interchanges two consecutive
values. If their preimages under \(w\) occur in increasing order, this
inserts just their ordered pair into the inversion set. In decreasing
order, it removes that pair. The resulting count changes by one. Each
step in an adjacent word therefore increases the inversion count by at
most one, and a nonidentity permutation has a descent in its inverse.
Removing such descents produces a word whose length is the inversion
count. This proves `weylReducedWord_length_eq_inversionCount`.

In a reduced word, prepending a simple reflection adds one inversion to
the suffix permutation. The inversion ends in the column whose image
under the suffix is \(i+1\). The simple Weyl matrix contributes its one
negative entry to exactly that column, so induction identifies the
column units of the product with `weylColumnSign`. Consequently
`simpleWeylWord_eq_weylMatrix` proves independence of the reduced
expression for the matrices over every field.

Banks, Levy and Sepanski, *Block-compatible metaplectic cocycles*, §2,
printed p. 141 (PDF p. 11), give the reduced expression construction and
its independence. The type A simple matrices use the sign convention of
§3, printed p. 146 (PDF p. 16). The column argument proves the type A
matrix independence directly. [DOI 10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)
