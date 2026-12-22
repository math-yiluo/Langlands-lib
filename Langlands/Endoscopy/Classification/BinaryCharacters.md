# Characters on the binary orthogonal identity torus

`BinaryCharactersStatement` gives two sufficient conditions for the abelian index-two branch of `LocalSystem.TemperedTests`. The compact case applies to every irreducible admissible smooth model of the full group. In the split case the conclusion concerns the packet at `Index.splitEven 1` on the given table. It includes every occurrence, even when several have the same label.

## The comparison used in the split case

`BinaryCoordinate` records an identification of the actual identity subgroup with the special orthogonal matrix group of a split binary space and a coordinate on that matrix group. In the eigenbasis from a chosen square root of the discriminant, the parameter $t$ has matrix $\operatorname{diag}(t,t^{-1})$. Conjugation by the specified matrix of determinant $-1$ acts by inversion. The first part constructs the coordinate once the square root and the identification are given. The identification is a group isomorphism. No topological conclusion about it is needed.

`LocalSystem.BinaryLines` asks for a representative of the given A-parameter and a character on an actual eigenline in each restricted model. Under the coordinate and the given reciprocity candidate, the value of the character at each Weil element must be an eigenvalue of its standard two-dimensional matrix. The test allows either weight. It does not require a positive form, nor does it specify a choice of extension of a character across the second component. The last part assumes this matching and the abelian index-two property and concludes `TemperedTests`. It leaves the identification of the packet characters with the Weil weights open.

## Mathematical origin

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §§1.5–1.6, pp. 19–22, give the boundedness and full orthogonal group conventions. Example 4.4.1, p. 89, distinguishes the split and nonsplit binary tori in the calculation of duality. The conditions here are a separate deduction for unitarity motivated by that distinction. The compact hypothesis is made directly, without asserting a classification of nonsplit models. The split test isolates the part of rank-one matching that suffices to bound a character.
