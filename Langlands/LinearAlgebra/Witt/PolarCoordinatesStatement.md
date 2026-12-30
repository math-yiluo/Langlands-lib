# Lagrangians and symmetric forms on subspaces

`Langlands.Witt.PolarCoordinates` states Fintzen–Kaletha, arXiv:2611.31396v1, Appendix A.2, Lemma A.2.1, pp. 73–74. For finite-dimensional $X$ over a field of characteristic different from two, the ambient space is $X\times X^*$. The form `Langlands.HeisenbergGroup.polarizedForm` for evaluation is
\[
\eta((x,\alpha),(y,\beta))=\beta(x)-\alpha(y).
\]

A `PolarData` value consists of $E\subseteq X$ and a symmetric bilinear form $b$ on $E$. `subspace` maps the kernel of $(x,\alpha)\mapsto b(x,-)-\alpha|_E$ on $E\times X^*$ into the ambient space. Unpacking membership in the image and identifying the two coordinates gives `mem_subspace`. Thus its elements are exactly the $(x,\alpha)$ with $x\in E$ and $\alpha(y)=b(x,y)$ for all $y\in E$.

The statement says this construction produces Lagrangians and every Lagrangian is produced by a unique such pair. The first projection recovers $E$, and `mem_subspace` recovers $b$ from any lifts of the vectors in $E$. The intersections with the two axes are the radical of $b$ and the annihilator of $E$, respectively. Transversality to $X$ is equivalent to nondegeneracy of $b$, and transversality to $X^*$ to $E=X$. In the latter case the subspace is the graph of the indicated map $X\to X^*$. Transversality is expressed by complementary subspaces. The classification and these consequences are stated without proof here.

For the computation of Lemma A.2.4, p. 76, `P.difference Q` restricts both diagonal forms to the intersection of the two domains using their inclusion maps, then subtracts the first from the second. Its pointwise evaluation is definitional.
