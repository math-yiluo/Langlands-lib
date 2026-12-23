# The sum over lifts of an unordered root basis

`LiftWeightStatement` isolates the step from (3) on p. 297 to the final
weight identity on p. 298 of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.3.10. The hypothesis on the orbit vectors is
the projection formula used there from II.1.7(11).

Write $A$ for the upper set of roots, $S$ for all lower roots and $r$ for
restriction. `rootLifts S res A` consists of the subsets $B$ of $S$ mapped
bijectively to $A$. The first assertion is the expansion

$$
\prod_{\alpha\in A}\sum_{\beta\in S,\ r\beta=\alpha}x_\beta
 =\sum_{B\text{ lifting }A}\prod_{\beta\in B}x_\beta.
$$

The indexing by sets keeps one term for each lift. For each such $B$,
`liftLevi` takes the orthogonal complement of the span of the normalized
coroots in $\mathcal A_R$. This is the intersection of their character
kernels in that space, denoted $\mathcal A_{L_B}$ in the argument.
The coroots have pairing one. The upper coroots form a basis of
$U=\mathcal A_M^G$ and lower characters restrict to the corresponding
upper characters on $U$. The vectors $\rho,\tau$ are proportional to the
respective coroots. For $\alpha\in A$ suppose
$\rho_\alpha=\sum_{r\beta=\alpha}\operatorname{pr}_U\tau_\beta$.
The second assertion gives $d_R^G(M,L_B)\ne 0$ for every lift and

$$
 w_\rho(A)=\sum_{B\text{ lifting }A}d_R^G(M,L_B)\,w_\tau(B).
$$

Here $w$ is `basisWeight` with the signed Euclidean volume of II.3.2.
This concerns the scalar attached to one upper basis. It does not require a
choice of orbit representatives or identify the ambient root data of a triplet.
