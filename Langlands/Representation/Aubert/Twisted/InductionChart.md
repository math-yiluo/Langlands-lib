# Terminal quotients and full normalized induction in connected coordinates

Let the two full parabolics have a common Levi containing the distinguished
outside involution. Use the same connected group and Levi charts for both
parabolics. The subgroup tests identify their restrictions with the two
connected decompositions $Q$ and $P$. The chosen component automorphisms
preserve both decompositions and the Levi embedding intertwines them.
`chartLevi_component` deduces the conjugation formula in Levi coordinates
from the ambient formula by evaluating on the embedded Levi.

`TerminalData.Coordinates` tests the two families against a specified
chart and requires the same permutation of the ordered root indices.
`TerminalData.functorChart` uses the terminal quotient transport, its
commuting-square lemma and `chartIso_component`. The corresponding
`Parabolic.functorChart` uses `stableChartIso_component`. Its square on
induced functions follows by evaluating at the inverse image of a point
under the component automorphism.

`Parabolic.terminalInductionIso` starts with a connected natural comparison
$D_k i_Q \simeq i_P D_r$ on a specified full subcategory of connected
Levi coefficients. Here the two $D$ denote terminal quotients at the
indicated degrees. The comparison must commute with the two induced
component operators up to a common scalar $z$ with $z^2=1$ for every
coefficient transport to itself. The resulting **full** natural isomorphism
has source the ambient signed terminal quotient of full $Q$-induction and
target the full $P$-induction of the signed Levi terminal quotient twisted
on the ambient group by `signCharacter z`. The full coefficient condition
is precisely the connected condition after restriction and change of chart.
The proof composes the two pairs of functor charts and applies
`ChartFunctor.lift`. In particular the Levi restriction need not be simple.

This is an internal comparison principle for the setting of AGIKMS
Appendix B. Oppositeness and the computation of the sign enter through
the connected comparison and its transport identity.
