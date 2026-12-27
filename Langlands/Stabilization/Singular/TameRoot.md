# The tame part preserves the centralizing roots

`RootUnitCondition` expresses the hypothesis on root values of Kottwitz, *Stable trace formula: elliptic singular terms* (1986), Proposition 7.1, p. 385. For each root $\chi$, either $\chi(t)=1$ or $|\chi(t)-1|=1$. In an ultrametric field this is precisely the condition that $1-\chi(t)$ be zero or a unit of the valuation ring.

`TameRootStatement` works over an ultrametric nontrivially normed field $k$ with $|p|<1$ for a prime $p$. Let $T$ be a split torus embedded as a closed subgroup of an affine group $G$ locally of finite type. Suppose $i(t)=su$ is a topological Jordan decomposition at $p$ with $s$ of order prime to $p$. Under `RootUnitCondition` there is a point $t'$ of the same torus with $i(t')=s$, and
$$\{\chi\in\Phi:\chi(t)=1\}=\{\chi\in\Phi:\chi(t')=1\},\qquad
\operatorname{Lie} C_G(i(t))=\operatorname{Lie} C_G(s).$$
The roots here are the nonzero adjoint weights for $i$. The tangent submodules are taken over $k$. This gives a comparison within the splitting field for use in a proof of good reduction by tame fixed groups.
