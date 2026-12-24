# The signed diagonal of a unitary Asai block

Let $D/F$ be the quadratic field of a unitary Levi, $s$ a Weil element outside the subgroup of $D$, and $\eta$ the quadratic character with this subgroup as kernel. Take a Weil lift $w$ of minus one for the given reciprocity family. Suppose a torus $t$ satisfies `StandardTorus` at $w^{-1}$ and $s$ for the standard parameters $X$. Let the coroot fibre over $\beta$ have `AsaiLabels` for a standard weight $\chi$.

`UnitaryAsaiDiagonalStatement` applies to any pair $P$ equivalent to the Artin factor pair of the signed Asai representation of $X_\chi$, with sign determined by the middle degree. Its Weil action at $w$ satisfies `UnitaryBlocks.SignedDiagonal`. This means that one can mark one member of each exchanged pair of absolute lines and precisely the fixed lines in odd unitary degree, with a triangular diagonal indexed by those absolute lines. At a line $\alpha$ the diagonal value is $t(\alpha)$ times $\eta(w)$ if marked, and $t(\alpha)$ otherwise.

The labels and signs describe the pinned action used to separate the Levi part of the Asai factor in the unitary calculation of AGIKMS, Appendix A.6, Lemma A.6.1. The inverse lift in the standard parameter and the original lift in the Weil–Deligne pair reflect the Artin convention.
