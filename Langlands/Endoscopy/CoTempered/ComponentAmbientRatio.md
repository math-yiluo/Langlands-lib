# Ambient character expression for a stable cell

Let $P_s=M_s U_s$ be the target parabolic and put $F=wQw^{-1}$. Here
`conjugateSource Q w` abbreviates [`Geometric.General.conjugate Q w`](../../Representation/Geometric/GeneralIntersections.md).
Suppose $R$ is the preimage in $P_s$ of the stabilizer
of the cell in $M_s$, as in `StableCell.ratio`. For $x\in R$ lying in
$M_s\cap F$, `StableCell.ratio_eq_ambient` gives the identity in $\mathbb C^\times$

$$
  \operatorname{ratio}(x)=\delta_{U_s}(x)/\delta_{U_s\cap F}(x).
$$

Here each $\delta$ is the complex character of the Haar modulus of
conjugation on the indicated subgroup. No square root occurs in the ratio.

This is an internal calculation for the geometric pieces used to compare
opposite induction with the terminal construction of AGIKMS, Appendix B.
The proof identifies the stabilizer in $P_s$ with $P_s\cap F$. Closedness
of $Q$ implies that of $F$ by continuity of conjugation. The kernel of the
split retraction is closed in a locally compact subgroup, so
`splitStagesAmbientHaarRatio_apply` applies. Passing this identity to
complex units gives the formula on the Levi stabilizer. Finally the Levi
projection fixes $x$, identifying both ambient character arguments with $x$.
