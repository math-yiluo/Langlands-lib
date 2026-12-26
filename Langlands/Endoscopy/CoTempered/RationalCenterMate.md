# The split center convention for opposite induction

Consider the signed full comparison of `RationalAssignedMate` in the
setting of AGIKMS v3, Appendix B.2–B.5. Let $Z=(r,r_0)$ record the split
center rank and its fixed rank. Write $\eta$ for the quotient character.
The convention of `CenterRanks.correction` is $\eta^{r-r_0}$.

Let $p$ be the complement of the embedded Levi simple roots for the
conjugated face, and $a$ the permutation on ambient simple roots.
The component action on the embedding implies that $p$ is stable, by
`map_exteriorRoots`. Take the Levi ranks to be `Z.levi a p`, adding
$|p|$ to $r$ and the number of orbits in $p$ to $r_0$. If the assigned
Levi extension differs from the terminal model by the corresponding
Levi correction $\delta$, the character on the whole comparison is

$$
\chi_{\operatorname{sgn}(a|_p)}\widetilde{\delta}
  = \eta^{r-r_0}.
$$

`CenterRanks.comparisonCharacter_eq` uses `CenterRanks.transfer` to
identify the two sides on the involution. Both are trivial on the
identity component, giving equality on the other coset by cancellation.
This also covers a transposition on the exterior roots.

`OppositeChart.centerMate` applies the identity to `assignedMate`. Its
inputs include the face compatibility, the two matching terminal
families and an equivalence to the specified corrected Levi dual for an
irreducible coefficient. It gives a `FullComparison` from opposite
induction to standard induction with the ambient correction. The rank
is determined by the restriction of the coefficient. The reindexing
`FullComparison.atCenter` preserves the linear map by `atCenter_apply`.
