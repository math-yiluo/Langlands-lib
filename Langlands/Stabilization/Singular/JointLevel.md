# A finite level for the full adelic test space

`JointLevelStatement` is a topological reduction for the source tests in Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §§9.1–9.3 on pp. 391–393, in particular the comparison (9.3.1). It keeps joint dependence at the archimedean places.

Let $F$ be a number field and $G$ an affine group scheme locally of finite type. Use the canonical topology on $G(\mathbb A_F)$. Fix `AdelicHaarFactors` at a finite level $S$. Thus the local subgroups $U_v$ are open, compact of volume one outside $S$ for the chosen local Haar measures, uniformly integral, and the subgroups defined by membership in $U_v$ away from any finite set are open.

Write $V_T$ for the adelic points in $U_v$ for all $v\notin T$. For each compact set $K$ and each identity neighborhood $W$, every sufficiently large finite set $T$ satisfies
$$
K\subseteq V_T,\qquad V_T\cap\ker(G(\mathbb A_F)\to\prod_{v\in T}G(F_v))\subseteq W.
$$
Here sufficiently large means containing a fixed finite set.

For every `IsAdelicTestFunction` $\varphi$ (continuous with compact support, plot-smooth infinite slices and open finite adelic left and right invariance), take all sufficiently large $T$, containing $S$ and all infinite places. Insert the points of the product at $T$ with identity components elsewhere and restrict $\varphi$ along this map. The resulting function $g$ is continuous and compactly supported on the finite product. Then `jointLevelTest` reconstructs $\varphi$ exactly as $1_{V_T}(x)g((x_v)_{v\in T})$.
