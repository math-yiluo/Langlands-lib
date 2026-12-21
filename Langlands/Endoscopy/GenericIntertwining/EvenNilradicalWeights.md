# Standard nilradical weights of quasi-split even orthogonal groups

Let $F$ be p-adic, $d\in F^\times$, and choose a square root of $d$ in any characteristic-zero extension field. For each standard flag of the quasi-split even orthogonal matrix model of dimension $2m+2$, `EvenNilradicalWeightsStatement` identifies the nilradical weights in the resulting split coordinates. It covers both the special orthogonal group and the full isometry group, including $m=0$.

On each side one restricts absolute coroots to the split centre of the connected Levi. The matrix test defining `nilradicalWeights` uses the parabolic subgroup in question. It requires a split central cocharacter pairing strictly positively with the coroot, whose exponent at the row is at least its exponent at the column of every nonzero entry of every element of that subgroup. The result is precisely the set of nonzero restrictions of positive absolute coroots. In the full group the test uses `Even.fullP s`, defined by the stabilizing flag `Even.stableFlag s`, and the restrictions use `Even.fullLevel s` for the original flag.

This is the p-adic even orthogonal endpoint calculation for comparing the normalizations in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, §1.7 and Appendix A.6, proof of Proposition 1.7.2. The archimedean case is separate.
