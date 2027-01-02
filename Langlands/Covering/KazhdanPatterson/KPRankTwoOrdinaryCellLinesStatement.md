# Ordinary complementary cells after discriminant insertion

`KPRankTwoOrdinaryCellLinesStatement` concerns the ordinary term in
`KPRankTwoRegularCellBalanceStatement`. Fix a number field with compact
additive adelic quotient and Hausdorff adelic matrix group. One choice of
maximal compact with Iwasawa and torus restriction data gives the height
cutoff `splitQuotientCutoff` with translation equal to the identity. Use
any of the indicated locally compact second countable Borel structures on
the determinant norm-one subgroup, a split Haar measure and a system of
period cells on the ordinary quotient.

Take a smooth compact infinite kernel and a Schwartz–Bruhat test at each
place of a finite set, with the integral subgroup indicators elsewhere.
The associated restricted action $B$ must have trace-class discrete
compression. For each outside word $l$ write $M_l$ for `jointMomentScale`,
$c$ for `kpTraceLinearSplitScale` and $H_l$ for `ordinaryWordOperator`.
Project the input of $M_l^{-1} c H_l B$ to the orthogonal complement of
the discrete spectrum. Transport the resulting operator by
`kpTraceLinearUnitary` and integrate its cell diagonal over the cutoff at
radius $r$. Write $F(r,l)$ for **$M_l$ times** that integral.

At each outside place $w$, the expression

$$
F(r,(w,4,-2)::l)-8F(r,(w,2,-1)::l)+16F(r,l)
$$

has a `LineAsymptotic`. After subtraction of a linear term in $r$ whose
coefficient may depend on the word, the limit is a `LineTrace` with one
family of densities for all words. The three terms insert the square of
$\operatorname{tr}^2/\det-4$ at $w$.

This is an internal specialization of the smooth ordinary cutoff problem.
`KPOrdinaryWordCellStatement` expresses the same scaled cell integral by
subtracting the discrete contribution from a joint period. This explains
why the assertion uses the complementary projection and both word scales.
