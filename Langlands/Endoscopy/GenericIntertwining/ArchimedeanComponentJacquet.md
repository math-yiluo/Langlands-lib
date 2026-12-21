# Restricting a smooth Jacquet integral to the special orthogonal group

AGIKMS v3 §1.8, p. 27 defines the induced Whittaker functional by a Jacquet integral with continuation. In the orthogonal case the unipotent coordinates are in the special orthogonal group. The restriction argument of §2.1, pp. 34–35, motivates the following construction for the smooth two-component model. Here “connected” refers to the algebraic subgroup, which may have disconnected real points.

Let $i:H\hookrightarrow G$ be the inclusion in `Component`, with $U\le H$. The character on $i(U)$ is transported across the isomorphism from $U$ onto its image. `pull` evaluates the connected functional on $h\mapsto F(i(h))$. Translation by $i(u)$ restricts to translation by $u$, which gives the transformation law even when the inducing space carries a reflection operator.

Given `Continues` on the connected induction, `pull_integral` identifies both the integrable function and its integral in the original Haar coordinates. The point of evaluation is $i(n)^{-1}i(w_0)$ and the factor is $\chi(n)^{-1}$. No second copy of the measure occurs. Constancy on the image of the connected maximal compact suffices for `pull_analytic` because it makes the restricted family flat.

`pull_whittaker` applies the connected normalized comparison to the restricted section, assuming the full operator restricts to that normalized map. Its conclusion is equality of linear functionals on the entire full induction. This argument neither requires multiplicity one on the full group nor establishes compatibility of the operators with restriction. It treats the ordinary branch.
