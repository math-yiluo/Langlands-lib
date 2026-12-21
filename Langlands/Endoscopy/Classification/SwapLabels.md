# Comparing Jordan labels across packet keys

This finite argument prepares the four branches of the packet sign
calculation in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
Proposition 5.1.2 and §§5.2–5.3. It uses the same tensor trace comparison
as the good-block analysis in §§7.1–7.2, allowing a change of classical group.

`block_iff` considers two occurrences in parameters with trivial Deligne
action in `StarFieldModels`. In these coordinates the trace is the product
of the trace of the irreducible Weil base with the sum of the diagonal
monomial coefficients of the Arthur representation. The proof expands the
matrix trace over the product basis, using `first_eq` and invariance of
trace under equivalence. Weil elements with the same image in the ground
group have equal images in the common field model. Equal bases and equal
lengths thus imply equality in `BlockTraceCatalog`. Conversely the same
block has the same first factor and length at both keys.

`WeilLabels` assumes a common injection of names into the irreducible Weil
classes, triviality on the Deligne group throughout the bounded co-tempered
family, agreement of the good bases and agreement of the infinitesimal
multisets on the chosen half of the paired summands. `classify` carries
`block_iff` back to these names. `labels` obtains `BaseLabels` by computing
the rank of the matrix representation. `same` shows that a change retaining
the old lengths preserves the retained blocks, even across keys.

`parity` applies `StarFieldModels.even_iff` to two good summands. `positive`
uses a weight at index zero of any paired summand to prove positivity of the
paired count. `derivatives` uses these two facts and the block comparison in
`Branches.derivatives`. The four branching inputs, character independence,
the support-rank sign and the rank-zero assertion for a reduced discrete
entry remain hypotheses.
