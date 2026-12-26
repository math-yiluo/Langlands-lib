# The projected geometric lemma and the table derivative

Fix one segment representation $Y$ in the table. Write $F$ for the corresponding actual Jacquet operator. The actual normalized induction operator $I$ is to be constructed. The target is `CuspidalDerivative F I`, comprising the commutation law $F I = I F + 1$ and the lifting of a nonzero Jacquet column to a constituent inducing back to its source.

`TableJacquetData.ProjectedCount` is an input on actual representations. For each irreducible residual model $\tau$ it requires an upper Levi of the indicated rank whose radical is a limit of compact subgroups and for which the normalized induction of $Y\boxtimes\tau$ is admissible. For each residual label $\sigma$ in that same group, take the following counts.

* $f(q)$ counts $Y\boxtimes q$ in the lower normalized Jacquet module of $\tau$, with zero at absent parabolics.
* On the support of $f$, $w(q)$ counts $\sigma$ in the normalized induction of $Y\boxtimes q$, again with zero at absent parabolics.

The required multiplicity of $Y\boxtimes\sigma$ in the normalized Jacquet module of the actual induction of $Y\boxtimes\tau$ is
$$
\sum_q f(q)w(q)+\mathbf{1}_{\tau=\sigma}.
$$
This is the single-cuspidal projection of the geometric lemma motivated by the Tadić formula in the derivative calculus of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §7 and Appendix C. The extra term has coefficient one, so the input is intended for twists distinct from their conjugate dual. The formula is assumed explicitly.

`StarTableCommutationStatement` assumes the tower, finite induction series, this projected formula with its geometric conditions, a positive rank irreducible supercuspidal segment, and the unimodularity and admissibility hypotheses of `LiftConditions`. Given the actual Jacquet counts, it concludes existence of an actual induction operator satisfying both clauses of `CuspidalDerivative`.
