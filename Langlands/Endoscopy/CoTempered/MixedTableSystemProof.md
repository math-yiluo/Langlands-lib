# Building the scope and controlling the second derivative

`mixedTableSystem` proves `MixedTableSystemStatement`. Write $B$ for the table of the local system cut at the standard degree of $G$, for the extension $K$, and $n$ for the rank `H.rank b` of a label $b$.

**Preliminary facts.** Three facts are proved first.

* Each available Levi step `H.levi M m M' ≠ none` satisfies `Within (B.index M) (B.index M')`. The family formula of the Levi tower gives the same family, and its degree formula $\deg M=\deg M'+2m$ gives the same parity of the degree.
* A packet occurrence in the cut carries a witness that its key lies within the degree bound. With this witness, the injectivity half of the pairing bijection in `StarTablePairings L G` identifies the underlying members, and subtype extensionality turns this into injectivity of the pairing of the packet of the cut at the key of the occurrence. `ComponentTemperedInput G` with `componentSubset_iff` gives component temperedness of the irreducible of every occurrence.
* Every key is presented in the table, by `L.presents K`.

**The selection system.** Fix a family index $G'$. Apply `MixedTableScopeStatement` with the separation statement, the actual Jacquet action, the first fact above, the block trace catalog, the presentations, and the tempered block labels at the key of each occurrence; this key is tempered. This gives a scope $A$ whose members are the occurrences $\xi$ with `Within G' ξ.key.G`, together with `Reads` for $A$. The fields `actual`, `step`, `missing`, `family`, `reads`, `tempered` and `binary` of `MixedComponentSelectionTable.System` are then the hypotheses or the facts above. Two fields remain.

* `sep`: let two members of the scope have the same parameter and the same values on its generators. Both are within $G'$, so their keys have the same family; this follows by cases on the three indices. `TableSeparationStatement`, applied to their labels, the catalog and the presentations, identifies their keys and then, using the injectivity of the pairing, the two occurrences.
* `keys`: `TableOcc.key_of_labels` identifies two tempered keys with vanishing bad parts, the same family and the same multisets of labels. It uses the labels on the two keys themselves, so it needs no packet member at either key.

**The endpoint groups.** Let $d\ge2$, $n>0$, $\deg M>0$, let $y$ lie in the family of $M$, and let $\deg y=\deg M+2dn$. The term $y$ itself has degree at least $1+4n>2$. For a term $z$ with a nonzero coefficient in the second power of the Jacquet operator at $b$ and $d$ applied to $y$, `TableJacquetData.Actual.reaches` gives a path of two available Levi steps of rank $n$ from the group of $y$ to the group of $z$. Each step preserves the family and lowers the degree by $2n$, so $z$ lies in the family of $M$ and $\deg z=\deg M+2(d-2)n$. If $d=2$, the indices of $z$ and $M$ have the same family and the same degree, so they are equal by cases on their constructors, and the uniqueness of indices in the table gives $z_1=M$. If $d\ge3$, then $\deg z\ge\deg M+2n>2$.
