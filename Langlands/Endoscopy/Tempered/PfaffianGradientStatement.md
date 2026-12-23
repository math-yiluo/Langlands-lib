# The skew trace gradient of the paired alternating sum

`Langlands.Endoscopy.Tempered.PfaffianGradientStatement` constructs the
matrix giving the differential of the additional even orthogonal invariant
on skew directions. This is a derived ingredient for the regular orbital
comparison in [AGIKMS v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4,
pp. 188–189. It combines the transformation laws for the alternating sum
with the skew line of unit increment in corank at most two.

Let $F$ be a complete nontrivially normed field of characteristic zero.
Fix paired coordinates $e$ from $\mathrm{Option}(\mathrm{Fin}(m))\times\{0,1\}$
to the index set, and write $P=\operatorname{pfaffianSum}(e,-)$. Give
matrices the entrywise supremum norm.

There is a continuous matrix-valued map $H$ such that at every matrix $A$
the function $P$ is strictly differentiable, $H(A)^t=-H(A)$, and
$$
dP_A(Y)=\operatorname{tr}(H(A)Y)\quad\text{if }Y^t=-Y.
$$
If $A$ is skew with rank at least $2m$, then $H(A)\ne0$. For every $A$,
every $g$ of determinant one and every nonzero scalar $c$,
$$
g H(g^t A g)g^t=H(A),\qquad H(cA)=c^m H(A).
$$
