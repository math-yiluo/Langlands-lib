# Recovering matrix families from scalar coefficients

`CompactTransfer.MatrixExtractionStatement` isolates an algebraic step motivated by Delorme–Mezo, *A twisted invariant Paley–Wiener theorem for real reductive groups*, §8.5 (8.7), p. 374. There the ordinary transform between two minimal compact types is described by scalar functions tensored with a full matrix space. This step supports realization under a finite bound on compact types in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.4 (2).

Let $V,W$ carry irreducible finite-dimensional complex representations $\rho,\sigma$ of a group $K$. Fix a complex subspace $M$ of functions from an arbitrary set $X$ to $\operatorname{Hom}(V,W)$. Assume that $M$ is preserved by precomposition with each $\rho(k)$ and separately by postcomposition with each $\sigma(k)$. These actions use the same $k$ at every parameter.

For any scalar function $g$ in the linear span of the coefficients $x\mapsto\ell(F(x)v)$ with $F\in M$, $v\in V$, $\ell\in W^*$, and for any fixed $T:V\to W$, the family $x\mapsto g(x)T$ belongs to $M$. This follows from Burnside's theorem and rank-one decompositions, without any topological condition on $K$ or $X$. Determining the scalar coefficient space in the ordinary transform remains a separate representation-theoretic problem.
