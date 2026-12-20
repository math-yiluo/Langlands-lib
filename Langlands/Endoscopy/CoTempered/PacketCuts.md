# Building a tower by cutting off one block at a time

`PacketCutsStatement` states the induction on the number of general linear blocks underlying the maximal reduction in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets*, §6.2. It links three descriptions of the same induction. `PacketStage` constructs a presentation from a splitting on packet support, `StagePaths` describes the maps used at a single cut, and `LocalTower` specifies the tower needed to reduce the scalar equations to the maximal cases.

Fix packet coordinates $A$, the operators $R$ and a predicate $H$ on maximal tests. `Prepared` requires an actual packet stage with `Realizes` for the counts, a multiplicity-free ambient packet, the hypotheses `Normalized` for the action, and `ResidualScalars` for the extensions at the identity Weyl element. When the stage has one block it must also satisfy $H$ on the chosen splitting.

`ClosedUnderCuts` asks that each presentation with $t+2$ blocks in a collection admit both of the following comparisons.

* Its permutation operators descend to a merged general linear induction with normalized operators equal to the identity, as in `Presentation.Permutations.Normalized`.
* There are presentations in the same collection with $t+1$ and one block respectively, and `StageMaps` for this cut. The intermediate level is common to these two presentations.

`AdmitsCuts` assumes `Normalized` at the root and asks for such a collection of prepared presentations containing the specific stage built from the given splitting. `PacketCutsStatement` concludes `HasTower` on that splitting, with $H$ at the maximal stages and general linear normalization throughout. The induction stops at zero or one block. For a longer presentation only the inner presentation requires further cuts. The occurrence paths at each cut are to be recovered using separation. The statement leaves the existence of the comparison maps, normalization, and the verification of the tests as hypotheses.
