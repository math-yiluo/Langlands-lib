# Descent of the smooth Whittaker equations

AGIKMS v3, Theorem 1.8.1, p. 27 and §2.1, pp. 34–36 distinguish the ordinary equation from the equation with $L(\epsilon)$ on the source. This module gives the reduction from the two equations on the full smooth orthogonal induction to the connected equations, then applies the specialization argument of `ArchimedeanEntireLine`. The subgroup is the algebraic special orthogonal group, regardless of the number of components of its real points.

For one parabolic, `JacquetPair` requires a smooth inducing Whittaker distribution, compatible charts (`Reflects`), and connected and full Jacquet families specified by their own integral and analyticity conditions. The families use the same measure, character and distribution. The equality with pullback follows by `FullJacquet.eq_pull`. Restriction onto the identity chart is surjective by choosing the same section on both independent charts or by using the graph isomorphism `stable` in the presence of a reflection. Thus a nonzero connected functional pulls back to a nonzero full one. Assuming `CuspidalJacquetExistence`, `exists_jacquetPair` gives such a pair for discrete series data with `GenericCell` on a cuspidal parabolic.

In `JacquetPair.lift_iff`, let $T$ be a connected operator compatible with the two chart relations. Its lift acts by $T$ in each chart. The full equation is equivalent to the connected equation by restriction and surjectivity. In the determinant minus one case with independent charts, write the full representative as $i(w)\epsilon$. The connected map now starts from $S=\epsilon P\epsilon^{-1}$ with representation $\sigma^\epsilon$ and parameter $\epsilon\nu$. `JacquetPair.liftOuter_iff` uses `Outer.liftOuter_iff` after identifying the two full families by uniqueness. Here it is restriction **after** $L(\epsilon)$ that reaches every section on $S$.

For an affine line $p$ the two conclusions at $\nu=p(0)$ of `JacquetPair.whittaker` and `JacquetPair.exceptional` are respectively
$$
  \Psi^w_{w\nu}\circ\operatorname{lift}(N(0))=\Psi_\nu,
  \qquad
  \Psi^{w\epsilon}_{w\epsilon\nu}\circ\operatorname{liftOuter}(\epsilon,N(0))
    =\Psi^\epsilon_{\epsilon\nu}\circ L(\epsilon).
$$
In the second formula $N$ is the family for the residual connected map on $S$. Pullback of the inducing representation preserves unitarity and composition with the split maps preserves affine lines. `EntireJacquet.line_of_smooth` supplies the two analytic families with continuity at specialization. `Chamber.line_whittaker` then gives the connected comparison in each case, allowing lines disjoint from the convergence cones.

Both conclusions assume the connected `Chamber` and `HilbertTests` hypotheses, including the local coefficient identity on a germ, the scalar limit, the operator normalization and regularity, as well as target admissibility and a preconnected comparison domain containing zero. The ordinary lift requires chart compatibility at zero. Identification of a particular normalized full integral with the indicated lift requires the corresponding operator restriction formula.
