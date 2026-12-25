# Labelled diagonals in reversed dual coordinates

`padicSignedArtin` proves `PadicSignedArtinStatement` for the p-adic determinant calculation in AGIKMS v3, Appendix A.6, Lemma A.6.1. The archimedean setting is separate.

Apply `padicArtinWeights` to remove the geometric norm diagonal at $w^{-1}$. Write the given triangularization as $C U C^{-1}$, and use the indexing bijection to identify the dimension with the number of labels. In `factorCoords` for $C$, pull the dual coordinate basis back to the Artin space. The formula `factorCoords_weil` says that its matrix entry at $(i,j)$ is $U_{ji}$. Reversing both the basis order and the label enumeration makes this transpose upper triangular and preserves the entry attached to each label.

Finally pull that basis back through the given equivalence of Weil–Deligne pairs. The intertwining equation gives equality of all matrix entries in the respective bases. No relation among the labelled values is needed.
