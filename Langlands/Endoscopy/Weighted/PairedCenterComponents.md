# Component orders after projecting the center equations

A `CenterPresentation` has nested subgroups $R_L$ of the character group $X$ and a map $q:X\to W$ with $R_0=R_L\cap\ker q$ for every $L$, where $0$ denotes the bottom element. Write $S_L$ for the saturation of $R_L$ in $X$. The two lattices of interest in the common comparison space are

$$\Lambda_L=q(R_L),\qquad H_L=q(S_L).$$

Here $H_L$ is `saturatedImage`. Saturation is taken before applying $q$. This distinction matters even when $W$ is a rational vector space.

## Orders from annihilators

`components` is the index of the annihilator of $S_L$ in the annihilator of $R_L$ on the complex dual torus. For the cocharacter group of a based datum, `components_eq_neutral` identifies the smaller group as the identity component in the evaluation topology. For a finite free abelian $X$, the finite annihilator quotient formula gives the nonzero component order $c_L=[S_L:R_L]$.

## Relative formula

Suppose $X$ is finite free and $W$ a rational vector space. `ker_inf_saturation` shows that $S_L\cap\ker q=S_0$. Indeed, a multiple in $R_L$ of any element of this intersection lies in $R_0$. Conversely $q$ kills $S_0$ by torsion freeness. In particular $R_L\cap S_0=R_0$.

The map formula for relative indices and the modular law give $[H_L:\Lambda_L]=[S_L:R_L+S_0]$. The remaining index $[R_L+S_0:R_L]$ equals $[S_0:R_0]$. Multiplication in the tower proves `components_mul_index`, namely

$$c_0[H_L:\Lambda_L]=c_L.$$

For a common finite-index sublattice $K\subseteq\Lambda_L$ this gives `common_index` in the form $[H_L:K]c_0=[\Lambda_L:K]c_L$. The Lean identity also holds for arbitrary subgroups $K\subseteq\Lambda_L$ with the convention that an infinite index is zero. The formula isolates the component contribution to the comparison of relative covolumes using only the integral equations in `CenterPresentation`.
