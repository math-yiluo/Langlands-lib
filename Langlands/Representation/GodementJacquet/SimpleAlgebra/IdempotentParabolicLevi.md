# The Levi projection for an idempotent parabolic

The module identifies the diagonal Levi and the projection used by normalized
idempotent induction. Here \(P_e\) is `parabolicUnits F he`, \(M_e\) is the
subgroup `leviUnits F` of units commuting with \(e\), and \(U_e\) is
`upperCornerUnits F he`.

`IdempotentParabolic.semidirectDecomposition` uses the multiplication
homeomorphism `parabolicUnitsHomeomorph` and the fact that \(P_e\) normalizes
\(U_e\). It supplies the semidirect product \(P_e=M_e\ltimes U_e\). The subgroup
\(U_e\) is the image of the additive upper corner, hence abelian. Its inner
conjugations therefore have modulus one, as recorded by
`upperCorner_isUnimodularModulus`.

`leviCornerEquiv` takes \(m\) to its compressions \(eme\) and
\((1-e)m(1-e)\). Its inverse adds the two corner units as elements of the
ambient algebra. The cross-products vanish by orthogonality of the complementary
idempotents. For the module topologies, compression and corner inclusion are
continuous linear maps. The unit value embeddings and continuity of addition
give continuity in both directions for the group equivalence.

`parabolicCornerHom_eq` shows that taking the two diagonal blocks of \(p\in P_e\)
agrees with projecting to \(M_e\) via the semidirect decomposition and applying
`leviCornerEquiv`. In the decomposition \(p=mu\), upper unipotent units \(u\)
have identity diagonal blocks. This is the comparison with the coefficient
map in `idempotentInducingRepresentation`.
