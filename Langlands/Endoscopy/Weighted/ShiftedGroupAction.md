# Compact conjugation on the group terms of a shifted Levi

This is the coefficient calculation for the ramified case in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, p. 155. Each surviving twist uses its own `PinnedLevi.ShiftedLevi.Matched` as in `PinnedShiftedDescent`. No common unramified identification of the shifted source groups is required.

`groupTerm` multiplies the group factor at the moved source by the Levi character of the transporter in that representative's fibre. `groupTerm_eq` identifies the character with the restriction of an ambient weight. `groupTerm_factor` applies the transported matched expansion to get the constant of this twist times the Lie factor at `A.point`. This is the point read from the inverse action of the same transporter.

To see that these points represent the entire rational stable orbit, `groupTerm_ne` uses the original diagram and the nonzero factors in its coefficient. The matched expansion therefore gives nonvanishing of the Lie factor, which implies membership by the support theorem. `point_representatives` uses the lift for the central shift for coverage and equivariance of the embedding for separation.

For a rational source chamber and an unramified lower torus, failure of unramified splitting at the source gives nontrivial barred inertia by `barredInertia_iff`. Under the neutral root condition, `nontrivial` then detects this inertia by a character on the integral points of the ambient adjoint torus.

`permutes` applies the compact permutation theorem to the representatives above. For each integral torus element \(z\) it gives one permutation \(e\) carrying the differential of the point under \(z\) to the rational orbit of the point indexed by \(e(c)\). The Lie factor and the group term both transform by \(\chi(z)\), since their ratio is the fixed scalar. If \(\chi(z)\ne 1\), `moves` shows that there are no fixed indices. Finally `group_sum_zero` reindexes the sum by this permutation for any weights invariant under the indicated orbital transport. The sum equals its product by \(\chi(z)\), so it vanishes.
