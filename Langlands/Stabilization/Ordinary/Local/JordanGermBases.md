# Bases of ordinary and stable distributions from nearby regular classes

Fix ordinary local data at a finite place with closed central images, convergent coherent orbital measures, representatives of the stable classes, and componentwise Levi embeddings into ambient groups. Let $p$ collect traces of representations trivial on the central images. Write $C$ for a finite set of trace values. Assume the semisimple and commuting unipotent lists of `TraceJordanCover` over $C$ in each component. Write $N$ for their total pair count as in `JordanGermBound`.

Let $L$ be the annihilator of the tests vanishing on regular indices near $C$. Write $B$ for its intersection with the stable dual. Then $L$ is the subspace `supportedOn` over $C$, and
$$
 \dim_{\mathbb C} B \leq \dim_{\mathbb C} L \leq N.
$$
The projection `shalikaProjection` is a Shalika representative. For every Shalika representative $g$ and every neighborhood $V$ of $C$, `JordanGermBasesStatement` gives the following two finite bases.

* Each element of the basis of $L$ is $g$ applied to a single ordinary orbital evaluation at an index with trace in $V$ and strongly regular image in the ambient group.
* Each element of the basis of $B$ is $g$ applied to a single stable row at such an index.

`HasGermRowBasis` indexes each basis by the finite ordinal of its dimension. The indices may differ between the two bases. Both bases may depend on $g$ and $V$.

This is a finite-dimensional consequence of `TraceGermSpansStatement` and `JordanGermDimensionStatement`. It gives a choice of rows for coefficient comparisons in the ordinary and stable Shalika terms in Arthur, *A stable trace formula III*, §3, (3.3)–(3.7). The support argument is related to Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, I.5.1(1), pp. 119–120. The statement concerns orbital distributions and imposes no weighted comparison identity.
