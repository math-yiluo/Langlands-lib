# Uniform approximation on a fixed compact box

`JointApproximationStatement` supplies an auxiliary approximation step for the joint dependence of the test functions in Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §9.3 on pp. 392–393, including (9.3.1). Its mathematical basis is the Stone–Weierstrass theorem with a compact cutoff on each factor.

Let $X_i$ be a finite family of locally compact Hausdorff spaces and $f$ a continuous complex function of compact support on their product. There are compact subsets $K_i\subseteq X_i$ such that $f$ vanishes outside $\prod_i K_i$ and for each $\varepsilon>0$ a finite complex linear combination $g$ of functions
$$
x\longmapsto\prod_i g_i(x_i),\qquad g_i\in C(X_i,\mathbb C),\qquad g_i|_{X_i\setminus K_i}=0,
$$
satisfies $|g(x)-f(x)|<\varepsilon$ everywhere. The functions inside the span form `boxProducts`. The same sets $K_i$ work for every accuracy. The approximation concerns continuous functions and the uniform error only.
