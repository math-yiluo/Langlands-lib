# Selection of paired operators from finite local data

`FiniteSelectionStatement` gives a sufficient criterion for the source selection in `ProjectedSourceStatement`. Its purpose is the index correction on the connected side of AGIKMS Remark D.2.2. Fix the packet-table row $P$ and write $q$ for its ambient index. Assume the identity component is locally compact and nonarchimedean and compact open subgroups of the full Levi are cofinal among its open subgroups.

For a specified family $(Y_z,T_z)$ of representations of the identity component with self-intertwiners, `FiniteLocal.Selection` has two alternatives. In both cases `PairedEquiv` identifies the representation directly or after the specified outer automorphism and transports the operator by the same equivalence.

* If the parabolic meets every component, use `FiniteLocal.Cover` and a series of connected Levi constituents. Assign a label $z$ to each fixed class and use the paired normalized map for that class. For each $z$, take all the Levi labels whose fixed tag is assigned to $z$. Require `ConnectedLevi.OrbitFibre` for this set and some representative, at index $q$, with one Borel Haar measure on the connected Levi. This asks for the restriction, equivalence and twist conditions of `LeviOrbitCountStatement`.
* If the parabolic is contained in the identity component, use `FiniteLocal.Inside`. Identify the residual occurrences bijectively with the labels and transport the connected operators on sections.

The conclusion is `SourceSelection` with total count $q$ for every label, together with $q\ne 0$ and $q^{-1}q=1$ in the trace scaling. In the covering case the count follows by grouping the resolution counts of `LeviResolutionStatement` and applying `LeviOrbitCountStatement`. In the contained case each occurrence already accounts for both cosets. The operator equivalences and the orbit data must be supplied for the given family.

## Source

* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §§1.5–1.6 and Appendix D.2, pp. 181–182, especially Remark D.2.2, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
