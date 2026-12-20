# Proof of the projected principal transfer criterion

In `principalDescent`, the connected test map is injective because it is transport by a homeomorphism followed by zero extension from an open subgroup. Thus any fixed lift of the same test coincides with the test itself. Conversely a fixed test is its own lift. This proves the matching equivalence. Forgetting the lift in a projected match immediately gives the hypothesis needed to apply the original ECR1.

Choose an element taking the first given regular index to the second by transitivity. It supplies the permutation and the pullback on the Lie algebra tests. At every scale where the chart intertwines the pullbacks, the difference of the two projected group tests is fixed by idempotence and has all stable evaluations zero by invariance. The auxiliary lemma `zeroMatch` shows that it matches the zero twisted test. Indeed the corresponding twisted orbit functions vanish pointwise, hence each integral and the entire finite weighted sum vanish. Passing to the table relation and using the equivalence proves `AdjointTests`.

Given $x$, choose successive transfers $z$ and $y$. Use $cd\,y$ as the target test. On the intersection of the two eventual sets of scales the orbital identities agree through $U_{n,i}(z)$ for every $i$. Idempotence fixes the projected test, yielding a projected match. Linearity followed by the second transfer identity, Fourier compatibility of the first transfer and its regular identity gives
$$
\sum_j B_j(cd\,y)
 = cd\sum_b N'_b(F'z)
 = cd\sum_r \Delta_r N_r(\gamma F x)
 = (c\gamma)d\sum_r \Delta_r A_r(x).
$$
Finally $|c\gamma|=1$ by multiplicativity. Together with the given positivity and orbit phases this proves `Transfers`.
