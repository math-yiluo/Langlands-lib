# Central traces on compact open invariants

`fixedCentralEnd ρ L z` restricts the action of a central element \(z\) of a group \(G\) to the \(L\)-invariants of a complex representation \(ρ\). This restriction is natural under representation equivalences. When \(z\) acts by a scalar and the invariants are finite dimensional, its trace there is that scalar times their dimension.

For a smooth representation with finite-dimensional invariants under a compact open subgroup \(K\), `ObjectRepFiltration.trace_fixedCentralEnd` expresses this trace as the sum of the corresponding traces on the \(K\)-invariants of the successive quotients in any finite filtration from zero to the entire representation. In particular, the formula applies when a character occurs in more than one factor.

The argument combines compact fixed-vector exactness with `PositiveTraceForms.trace_eq_add_of_exact`. The inclusions and quotient maps on invariants intertwine the central actions. Applying the resulting trace identity at each step and summing cancels all intermediate terms. This adapts the filtration argument for weight dimensions in `Langlands.BaseChange.UnramifiedWeylJacquetSupport.Weyl` to traces without any diagonalizability hypothesis.
