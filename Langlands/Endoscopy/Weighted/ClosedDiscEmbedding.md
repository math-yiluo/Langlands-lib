# Centralizer sections in closed-disc charts

For any centralizer family of a Springer datum over a power series disc,
`referenceLoop_integral` shows that the reference homomorphism sends
integral loops to integral loops over any test algebra. Indeed a positive
representative is a section over the disc. Compose this section with the
base change of the centralizer map and use `Loop.restrict_positive` on
both groups.

Let $X$ be smooth of relative dimension one over an algebraically closed
field $k$, with chosen coordinates. Use the test $k$ over itself. Take
a parameter $a$ in $C$, a group scheme $G$ over $X$ acting on $V$, an
invariant map $\chi:V\to C$, a commutative group scheme $J$ over $C$
with stabilizer evaluation, and a Higgs object $P$ at $a$. At a closed
point choose a frame of $P$ on the disc and a `ClosedDiscChart` for an
open in $V$, with group $T$ and level $U$.

`ClosedDiscChart.translateSection` is the homomorphism from puncture
sections of $a^*J$ to $T$ obtained by applying `punctureLoop`, the
reference loop homomorphism at the framed field, and the inverse chart.
`toLoops_translateSection` computes its image in the loop group.
`translateSection_level` sends restrictions of disc sections into $U$ by
the chart's level condition and the integrality result above.

If $J$ is flat and locally of finite presentation, `represents_section`
says the resulting translation represents the local loop label. The loop
of the given section witnesses both equalities defining `Represents`.
If in addition $X$ is integral, separated and topologically Noetherian,
$J$ is affine over $C$ and $G$ is smooth affine over $X$, then
`represents_principal` applies this to a rational point restricted along
the field leg of `closedDiagram`. The label is exactly its principal
label by `principalLabels_loop`.
