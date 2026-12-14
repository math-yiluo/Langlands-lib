# The division group over the totally real subfield

For number fields $E\subset F$ and a division ring $A$ with compatible algebra structures, finite dimensional over both fields, let $G_d$ and $G_e$ denote the unit groups of $A$ over $F$ and $E$ respectively. In the CM setting, a conjugate pair of finite places of $F$ lies over one place of $E$. The comparison below keeps this pair in a single factor.

`divisionRealBaseAdelicEquiv` is a topological group isomorphism
$$G_d(\mathbb A_F)\simeq G_e(\mathbb A_E).$$
`divisionRealBaseAdelicEquiv_units` identifies its coordinates with `divisionAdelicTensorUnitsEquiv`. By naturality of the affine point coordinates, evaluation at any place of $E$ is projection on the adelic tensor factor (`divisionRealBaseAdelicEquiv_atPlace`).

For a finite place $v$ of $E$, `divisionRealBaseFactors` identifies $G_e(E_v)$ topologically with the product of $G_d(F_w)$ over $w\mid v$. The theorem `divisionRealBaseFactors_atPlace` proves that regrouping an adelic point, projecting at $v$ and taking the $w$ component gives its original component at $w$.

## Origin

These comparisons follow from `FiniteAlgebraUnits.affinePointsContinuousEquiv`, the adelic tensor isomorphism `divisionTensorAdelesEquiv` with `adelicTensorUnitsEquiv`, and `finiteDivisionFactors`. The finite projection identity follows by tensor induction. For a pure tensor the map takes its adelic coefficient through the inclusion of completions and leaves its $A$ coefficient unchanged. The proof then uses `divisionAdelicTensorUnitsEquiv_atPlace_val` and `divisionTensorAdelesEquiv_place` to identify this with evaluation over $F$.
