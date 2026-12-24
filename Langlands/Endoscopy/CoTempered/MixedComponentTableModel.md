# The Jacquet table at the smaller mixed member with component-tempered input

`MixedComponentTableModelStatement` assembles `MixedComponentBranch.FamilyTable` for the distinguished block of good type in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §7.6, pp. 132–137. It relates the comparison of the mixed standard modules to the Jacquet argument for the member of the smaller induction. This is a derived step in case (4c) of Lemma 7.2.3.

Use the smaller action, the selected residual occurrence and a mark over that occurrence. The factors of the mark are those of the smaller member input. The mark uses the original supercuspidal label, and the residual standard family agrees with the selection. Assume the replacement and top comparison statements, self-duality on the original parameter, a negative derivative model for the original marked line and embeddings into opposite standard inductions.

`MixedComponentTableModel.Data` specifies the remaining compatibilities.

* Both Aubert embeddings agree with the forward table permutation. The dual of the ambient pairing comparison agrees with the assigned duality. The comparison and erasure maps carry the inserted generators to the indicated generators of the other one-block presentations.
* The ambient swap and its derivative inputs are given. The tempered labels keep the residual blocks and give the two inserted copies their common name and length. The family reads the packet and its standard factors as in `MixedTableScope`. Both standard characters agree with the same induction operator, whose nonzero inputs among table occurrences lie in that family.
* On a different line or below the chain one has the enlarged predecessor data with the stated chain invariants. On the same line at or above the top, `MixedComponentTop.FamilyPositive` supplies the induction and derivative comparisons, including the endpoint row when the two chain lengths coincide.

The conclusion gives the agreement of the standard families, the inverse duality identities, the group inequality, the two support assertions at the computed parameters and the top comparison at the chosen summand, together with the remaining data of `MixedComponentBranch.FamilyTable`. Construction of the operator models is a separate hypothesis here.

The selection uses `MixedComponentSelect.FamilyInput`. Its temperedness test is confined to the residual group and the groups of standard degree greater than two. The calculation uses the selected occurrences with that degree restriction.
