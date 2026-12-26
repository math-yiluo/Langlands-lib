# Lie factors and regular slices at a Kostant value

`Langlands.Endoscopy.Tempered.KostantSlicesStatement` relates the Lie splitting
calculation to the regular nilpotent comparison of AGIKMS, Appendix D.4,
pp. 188–189. This is a derived statement. The pinned normalization comes from
Kottwitz, *Transfer factors for Lie algebras*, §§5.5–5.9, especially (5.1) and
Theorem 5.1, in the form [KostantSplittingStatement](KostantSplittingStatement.md).

Let $A$ be a row of orbital integrals. Assume that multiplying its reference
weights $u_j$ by any scalars $w_j$ gives regular slices of coefficient
$w_{R(r)}$ at every regular label $r$. The action of the rational group $M$
maps equivariantly into the action on the geometric space $X$, with group
image fixed by Galois. Assume that a rational translate of the term indexed
by $R(r_0)$ maps to the Kostant value $Y$. The pinning, chart, transport to
the regular Cartan vector and inversion-set correction must satisfy the
hypotheses of the Lie splitting calculation.

For each related pair in the row take a transporter $b_j$ from $Y$ to the
image of the representative. The character of the splitting class at $b_j$
is assumed to be $(\Delta_I\Delta_{III})^{-1}$. The root term
$\Delta_{II}$ is the linear product with root arguments equal to the chosen
$a$-data. Write $L_j$ for the factor of the resulting Lie orbit at that
representative, with $\Delta_{II}$ as its root scalar.

Then the weight with epsilon removed is $w_j=L_j$ in the prime convention
and $w_j=L_j^{-1}$ in the other convention. The regular slices for weights
$u_j w_j$ have coefficients $\Lambda(r)=w_{R(r)}$, with $\Lambda(r_0)=1$.
Restoring the Whittaker constant gives regular slices of coefficient
$\epsilon\Lambda(r)$ and the transfer weight at $R(r_0)$ equals $\epsilon$.
Discriminants and measure normalization enter through $u$. This statement
assumes the slice and comparison data and leaves the numerical value of the
epsilon constant open.
