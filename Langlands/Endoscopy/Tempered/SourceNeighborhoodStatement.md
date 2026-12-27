# From local comparison of transfer factors to ordinary source rows

`Langlands.Endoscopy.Tempered.SourceNeighborhoodStatement` is a derived reduction for the source side of the character expansion used in AGIKMS, Appendix D.4, pp. 188–189. It separates the pointwise transfer factor comparison on the exponential chart from the assertions about whole rational orbits and their measures.

Let $F$ be a nonarchimedean local field of characteristic zero, $G,H$ affine groups locally of finite type, and $G$ connected reductive. Write $e$ for an exponential chart on the rational Lie algebra of $G$ at zero. The data $D$ for ordinary Lie transfer have finite fibers in the sense of `OrdinaryFinite` for an extension $K/F$, admit cutoffs, and satisfy square homogeneity. Source points related to a target row are regular.

Fix an identity-twist group datum $T$. For a target point $Y$ and group index $c$, `ChartRows.SourceAt D e T Y c` is the conjunction of two conditions for $X$ in the chart source.

* $X$ is related to $Y$ exactly when $e(X)$ is rationally conjugate to a representative of row $c$.
* For each such representative $b$, writing $g_b=T.\mathrm{rep}(c,b)$, its group weight is $\Delta(Y,X)$ times the normalized group discriminant factor at $g_b$.

Assume that for every sufficiently small $Y$ in the row set of $D$ some $c$ has this property. Then $\Delta(Y,X)$ is invariant under rational conjugation of $X$ for every row $Y$ and every $X$, including outside its support.

Moreover, for all sufficiently small $Y$, take any ordinary row above $Y$ and any $c$ satisfying `SourceAt`. Suppose that a nonempty group row implies the existence of a related Lie source point, that the group representatives lie in a single geometric class with no two rationally conjugate, and that the group centralizer measures give the largest compact open subgroups volume one. Then `ChartRows.Fiber` holds for the group row and the measured ordinary source row of every convergent Lie kernel with compactly normalized measures. This includes chart coverage on both sides. The proof of `SourceAt` for a particular transfer datum is a separate input.
