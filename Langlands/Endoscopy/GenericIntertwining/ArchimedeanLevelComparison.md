# Whittaker comparison through induction in stages

The maximal-step argument in AGIKMS v3, §§2.1–2.3, reduces a Whittaker equation to one in a Levi. This module implements the transfer for smooth real reductive induction in the convention of §1.7, pp. 24–26, and Theorem 1.8.1, p. 27. The reduction keeps the residual scalar of a single step.

For outer pair $P$, inner pairs $Q,S$ and an inner lift $w$, let $J$ be the inner operator at $x$. Suppose $F,H$ are refined sections at $(x,y)$ and $(wx,y)$ with $H_g=J(F_g)$ on every translate of the outer zero Levi. If $c\Lambda'(Jf)=\Lambda(f)$ for every inner section, `LevelAction.compare` proves
$$
c\,\Psi'_y(H)=\Psi_y(F)
$$
for the corresponding `RefinedJacquet` families. It takes a complex line from $y$ to a point in both outer convergence chambers. Flat transport preserves the level identity along this line. Near the chamber point equality follows by applying the inner equation inside the common outer integral. Analytic continuation on the line gives the claimed equality at $y$, even if the outer integrals diverge there.

`OnLevels.comparison` uses this calculation on compact-finite inputs to the normalized operator. `target_value` identifies the target of the ambient lift with the refined target, leaving the underlying section unchanged. `ComparisonAt.of_compact_finite` extends the identity to all smooth sections by continuity and density in the smooth presentation. It requires continuity of both functionals and of the regular operator.

`JacquetStages` packages the smooth inducing functional and its entire family together with `HeredityData` in a translated outer chamber. These give the required continuity by evaluation at the identity and the refined family by `RefinedJacquet.of_heredity`. `OnLevels.comparison_of_stages` therefore transfers the inner `ComparisonAt` to the ambient family with the same scalar. It assumes unitary inducing data, an outer cell with s-finite measure, the two compatible sets of Jacquet data, the relation `OnLevels`, membership of the base points in both regular domains and regularity of the ambient operator. This argument does not assert existence of those families.
