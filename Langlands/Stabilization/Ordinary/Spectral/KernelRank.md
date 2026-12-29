# Finite rank of level kernels from admissibility

This is an internal lemma for the compact kernels used in level trace interpolation in the setting of Arthur, *A stable trace formula I*, §3, pp. 38–39, and §6, pp. 88–89, especially (6.6). It supplies the finite-rank condition of `LevelKernel` one unitary class at a time. It uses the intertwiner argument of `HarishChandraCompactFiniteTestTrace` on continuous compactly supported functions, with the actual integrated action of `UnitaryClass`.

Let $G$ be a second countable topological group with Borel Haar measure $\mu$, and $K$ a subgroup. `KernelRank.left` is the representation by $L_k f(y)=f(k^{-1}y)$. Assume that the orbit span $S$ of $f\in C_c(G,\mathbb C)$ under this representation is finite dimensional. Assume also `IsAdmissibleGKModule` for the restriction to $K$ of the underlying linear representation of $\pi$. This means the spaces of intertwiners from continuous finite matrix representations are finite dimensional.

`KernelRank.finite` proves that $\pi(f)$ has finite-dimensional range. First every element of $S$ is continuous and compactly supported, by stability of this class under translations and linear combinations. The proof builds the inclusion `includeTest` into the space of compactly supported continuous functions. The orbit map of any element of $S$ is continuous in the topology induced from the product of copies of $\mathbb C$ indexed by $G$, by continuity at each coordinate. Finite dimensionality then gives continuity of every coefficient of the representation on $S$.

By `finiteDimensional_intertwiningMap_of_isAdmissible`, the space of intertwiners from $S$ to the representation space of $\pi$ is finite dimensional. For any vector $x$, the map $b\mapsto\pi(b)x$ is such an intertwiner. The proof uses left invariance of Haar measure and moves the bounded operator $\pi(k)$ through the integral. Evaluation of intertwiners at $f$ therefore has image containing the whole range of $\pi(f)$.

This argument requires no particular matrix realization of the orbit span as input. Admissibility and finiteness of that span remain hypotheses.
