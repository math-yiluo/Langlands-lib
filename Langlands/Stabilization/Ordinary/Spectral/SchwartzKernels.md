# Schwartz–Bruhat kernels at finite places

Arthur, *A stable trace formula I*, §3, pp. 38–39 and §6, pp. 88–89, especially (6.6), motivates using local test functions to distinguish the inducing characters in a spectral transfer row. The following results supply the finite-place kernel hypotheses for that method. They are derived facts about test functions on a totally disconnected locally compact Hausdorff group $G$.

`KernelRank.schwartz` sends a Schwartz–Bruhat function to the same function in $C_c(G,\mathbb C)$. Its image is already a vector space. `schwartz_algebra` proves that the span is a `KernelAlgebra`. For $x\ne y$ a compact clopen neighborhood of $x$ inside the complement of $\{y\}$ has an indicator separating them. Taking a compact clopen neighborhood of $1$ gives nonvanishing there. Pointwise products and complex conjugates preserve local constancy and compact support. For `schwartz_translated`, the Hecke left translate by $x$ has value $f(y)$ at $xy$. This last assertion holds on any topological group.

`schwartz_finite` gives the local finite-vector condition of `KernelRank.LocalTypes` for any compact subgroup $H$ of $G$. Choose a compact open subgroup $U$ fixing $f$ on the left by `TestFunction.commonCompactOpenBiInvariance`. For $k\in H$, all $l$ sufficiently close to $k$ in $H$ satisfy $l^{-1}k\in U$. Hence $f(l^{-1}y)=f(k^{-1}y)$ simultaneously for all $y$. The orbit map is locally constant on a compact space and has finite image, so its span is finite dimensional. In particular the choice of $H$ can be independent of $f$.

These local assertions leave the archimedean factors, admissibility at the level, lifting through the central projection and the character matching identities to be supplied separately.
