# An additive lattice for the alternating orbit form

The generic coefficient in [AGIKMS, Appendix D.4, pp. 188–189](https://arxiv.org/abs/2410.13504v3) can be studied using shrinking subgroups with a Whittaker character. `AdaptedLatticeStatement` supplies the additive duality for this approach.

Let $Y$ be finite dimensional over a nonarchimedean local field, $\beta$ symmetric and nondegenerate, and $\psi$ a nontrivial continuous unitary additive character. Suppose $d$ is linear, $B(m,y)=\beta(dm,y)$ is skew-symmetric and $q$ is a continuous linear projection satisfying $B(qm,y)=B(m,y-qy)$. In particular the two projection summands are isotropic. The result produces a compact open additive subgroup $L$. For each nonzero $t$, the subgroup $N=tL$ is $q$-stable and

$$
dm\in tL^\perp\quad\Longleftrightarrow\quad m\in N+\ker d,
$$

where $L^\perp$ uses $\psi\circ\beta$. For any biadditive bracket $b$ and center $x$ satisfying $B(m,y)=\beta(x,b(m,y))$, this last condition is also equivalent to triviality of $y\mapsto\psi(\beta(-t^{-2}x,b(m,y)))$ on $N$. This is the inverse character used in the compact Whittaker type. The assertion concerns additive subgroups and imposes no integral basis or residue characteristic restriction.
