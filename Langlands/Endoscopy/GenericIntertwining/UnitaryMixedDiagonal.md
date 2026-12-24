# The signed diagonal of a mixed unitary block

Let $D/F$ be the quadratic extension for a unitary Levi, $s$ an outside Weil element, $\eta$ the quadratic character with kernel the subgroup of $D$, and $w$ a Weil lift of minus one for the chosen reciprocity family. Suppose $t$ satisfies `StandardTorus` at $w^{-1}$ and $s$. Let the fibre over $\beta$ have `InducedLabels` for the standard weights $\chi,\chi'$.

`UnitaryMixedDiagonalStatement` concerns a Weil–Deligne pair $P$ equivalent to the induction from $D$ to the base of the Artin factor pair of $X_\chi\otimes X_{\chi'}^\vee$. It asserts `UnitaryBlocks.SignedDiagonal` for $P$ at $w$. In a triangular form indexed by the absolute lines over $\beta$, the entry at $\alpha$ is $t(\alpha)$ on an unmarked line and $t(\alpha)\eta(w)$ on a marked line. The marking distinguishes one line of each pair exchanged by descent.

This is the mixed block calculation for the classical cocycle in AGIKMS, Appendix A.6, Lemma A.6.1. The two rectangles of absolute lines match the two cosets in induction. For an outside element the diagonal on the square determines a pair of opposite values on these rectangles.
