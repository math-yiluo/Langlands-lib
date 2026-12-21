# Multiplicity of a selected orbit in Levi restriction

For a family of full representations whose admissible restrictions split into labelled irreducibles, count the summands with labels in a set $A$. The labels index inequivalent admissible connected representations and must all occur. The set of full occurrences meeting $A$ is `ConnectedLevi.hits`. Assume the fibre conditions `ConnectedLevi.OrbitFibre` for one representative $d$ in $A$.

* In the first case at most one full occurrence meets $A$ and its restriction is equivalent to the representative. The count is one.
* In the second case a specified involution represents the second coset and induces a Haar preserving action on the subgroup. The full occurrences meeting $A$ are irreducible and inequivalent, all contain the representative on restriction, and are closed under the sign twist. The conjugate of the representative has a label in $A$. The count is two.

`LeviOrbitCountStatement` is a consequence of `CliffordRestrictionStatement` and character interpolation for the connected family. The relevant character test is one on the selected labels and zero on the other labels. This gives the multiplicity needed in the connected comparison of AGIKMS Remark D.2.2, allowing both repeated and conjugate constituents. The formula concerns the total across the selected labels. It requires no equality of their separate multiplicities.

## Source

* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §§1.5–1.6 and Appendix D.2, pp. 181–182, especially Remark D.2.2, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
