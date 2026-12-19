# The negative simple sum for a quasi-split unitary group

`Langlands.Endoscopy.UnitaryRegular.UnitaryRegularStatement` formulates
the unitary calculation of [Atobe et al., arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.5, p. 192, using the signed antidiagonal $J$ and the simple
root vectors of Appendix A.3. Let $E/F$ be a quadratic field extension
in characteristic zero and $c$ its nonidentity automorphism. For each
size $N=n+1$ the rational Lie algebra consists of the matrices satisfying
$${}^tc(X)J+JX=0.$$

Using one-based indices, `upper t` is $\sum_{i=1}^{N-1}t_iE_{i,i+1}$.
It satisfies this equation exactly when $c(t_i)=t_{N-i}$ for all $i$.
The matrix `opposite` is $Y=\sum_{i=1}^{N-1}E_{i+1,i}$. It satisfies the
Lie algebra equation and $Y^N=0$, $Y^{N-1}\ne0$. Thus the representative
has the full nilpotency index, including the case $N=1$.

For every rational Lie algebra element $X$ the image in $E$ of
$$\tfrac12\operatorname{Tr}_{E/F}(\operatorname{tr}(XY))$$
equals $\sum_i X_{i,i+1}$. On the upper nilpotent Lie algebra this is
the linear functional used with the additive character in Appendix D.5.
The formula identifies its representative for the specified form.
