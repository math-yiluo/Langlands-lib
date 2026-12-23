# Selection on a bounded Jacquet table

The mixed case of AGIKMS §7.6, pp. 132–137, uses a tempered member on the smaller group and controls the Jacquet modules of an induced representation. `MixedTableSystemStatement` supplies two ingredients for this argument in the local packet model.

Cut the local system at the standard degree of $G$ and use the table for the extension $K$. Assume `MixedTableScopeStatement` and `TableSeparationStatement`. On the local system assume `ComponentTemperedInput G` and `StarTablePairings L G`. Also assume the bound of two on the degree of any key whose group has an abelian subgroup of index two in the indicated sense. Use an actual Jacquet action, a Levi tower, a block trace catalog, compatible tempered block labels and the transfer assertion `AbsentTransfer` at every occurrence. The labels are required for every tempered key for $K$, including keys outside the degree cut and keys with empty packet.

For each family index $G'$ there is a scope on the spectrum carrying [`MixedComponentSelectionTable.System`](MixedComponentSelectionTable.md) for $G'$. The second conclusion controls the possible groups of terms at the endpoint. Write $n>0$ for the rank of the marked label and take $d\ge 2$. Let $y$ lie in the same family as a group $M$ of positive degree and have degree $\deg M+2dn$. Then $y$ itself and every term supported in the second Jacquet derivative at this label and $d$ have group $M$ or degree greater than two.

These conclusions leave the Jacquet action, block labels and missing-block transfer as inputs. They do not identify the inducing representation or assert a character comparison.
