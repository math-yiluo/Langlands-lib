# Why the component divisor is unchanged in the Levi

`Langlands.Endoscopy.Weighted.regularCentralizer` proves
[`RegularCentralizerStatement`](RegularCentralizer.md). For each representative
$\delta_r$, put $C_r=Z_G(\delta_r)$ and write $H_r$ for the supplied subgroup
of $C_r$. The key hypothesis is commutativity of the **full** stabilizer $C_r$.

If $x\in C_r$ and $a\in A$, the inclusion $A\le C_r$ lets us regard both
as elements of $C_r$. Applying `Subtype.val` to their commutation equality
gives $ax=xa$ in $G$. By `Subgroup.mem_centralizer_iff`, this puts $x$ in
$Z_G(A)=M$. We now have $H_r\le C_r\le M$. For each of $C_r$ and $H_r$,
`Subgroup.map_subgroupOf_eq_of_le` recovers the original subgroup by
restricting to $M$ and mapping back along `M.subtype`.

Write $K^M$ for `K.subgroupOf M`. With $C_r\le M$,
`Subgroup.relIndex_subgroupOf` gives
$$
 [C_r^M:H_r^M]=[C_r:H_r].
$$
The right side is `Subgroup.relIndex (H r) (B.centralizer (δ r))`.
Lean takes the symmetry of the equality for the pointwise conclusion.
After unfolding [`transferredRegularSum`](RegularSupport.md), `Finset.sum_congr`
rewrites the Levi denominator to the ambient one at each $r$. This leaves
$\Delta_r J_r$ unchanged. The proof covers an empty family and uses no
cancellation, so it also applies when Mathlib records an infinite index as zero.

In Waldspurger, *À propos du lemme fondamental pondéré tordu*, §2.4
(pp. 123–124), the orbital integral carries the reciprocal ambient index.
Section 2.8 (p. 127) identifies the connected centralizers in the application,
and §4.4 (pp. 144–145, formula (2)) uses the Levi index in descent. The
argument here compares the two indices for the same $H_r$. Identifying
$H_r$ with the rational points of an algebraic identity component and
computing any transfer determinant are separate issues.
