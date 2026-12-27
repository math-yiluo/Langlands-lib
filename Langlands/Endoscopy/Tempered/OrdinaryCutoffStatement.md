# Uniform control of the two fibers of an ordinary Lie comparison

`Langlands.Endoscopy.Tempered.OrdinaryCutoffStatement` derives a neighborhood form of the bounded support comparison for ordinary Lie algebra transfer. It is used to fit the rational orbits into prescribed charts for the character expansion in AGIKMS, Appendix D.4, pp. 188–189.

Let $G,H$ be affine groups locally of finite type over a nonarchimedean local field $F$, let $K/F$ be a field extension, and let $D$ be ordinary comparison data. Assume `OrdinaryFinite K D`, the cutoff property `AdmitsCutoffs` for the ordinary source and target rows, and `KernelRows.Homogeneous D`. The last condition says that simultaneous dilation by a nonzero square preserves the row condition and leaves the factor $\Delta$ unchanged, including where it vanishes.

For every pair of neighborhoods $U,V$ of zero in $\mathfrak g(F),\mathfrak h(F)$ respectively, there are neighborhoods $A,B$ of zero in those same spaces, with $B$ clopen, satisfying the following conditions for every $Y$ in the row set of $D$.

* Membership in $B$ is constant on the rational points conjugate to $Y$ over $K$.
* If $X$ is related to $Y$ by `D.image` and the $G(F)$-orbit of $X$ meets $A$, then $Y\in B$.
* If $X$ is related to $Y$ and $Y\in B$, the $G(F)$-orbit of $X$ meets $U$, and each $H(F)$-orbit in the rational points conjugate to $Y$ over $K$ meets $V$.

The last condition only applies to rows with a related source point.
