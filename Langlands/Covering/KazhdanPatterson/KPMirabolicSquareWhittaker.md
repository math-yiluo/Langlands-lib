# Whittaker functionals from square sums on the mirabolic group

`MirabolicRank.KPMirabolicSquareWhittakerStatement` gives a nonzero Whittaker functional for a smooth representation of a covered mirabolic group with unitary scalar action of the kernel, given a nonzero smooth dual vector satisfying `HasSquareBound`. The character on the lifted upper unipotent group is the entrywise character of the supplied nontrivial unitary additive character. The resulting functional kills any vector whose coefficient against the initial dual vector vanishes identically.

This internal criterion is proved by `kpMirabolicSquareWhittaker` by induction on the column dimension. In dimension zero the upper unipotent group is trivial. Otherwise `kpColumnFunctionalBound` supplies a nonzero standard column form $L$ that is smooth and square bounded on the predecessor. The restricted representation has unitary kernel action there. Apply the induction hypothesis with $L$ to obtain a form $\Lambda$ on the same vector space.

For any column $a$ and vector $v$, all predecessor translates of
\[
 \rho(u(a))v-\chi(a)v
\]
are killed by $L$, because the predecessor preserves the standard column character $\chi$. Hence $\Lambda$ kills this difference by the extra vanishing assertion of the induction hypothesis. The factorization `exists_radical_mul_successor` together with `entrywiseCharacter_radical` and `entrywiseCharacter_successor` gives the full Whittaker transformation law. Finally, if the initial functional kills an entire orbit, then `kpColumnFunctionalBound` gives vanishing of $L$ on that orbit and induction gives the required vanishing of $\Lambda$.
