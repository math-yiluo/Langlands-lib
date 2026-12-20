# Connected traces on projected principal tests

`Langlands.Endoscopy.Generic.PrincipalReadsStatement` supplies the first
trace comparison in `ClassicalPacket.PrincipalInput` for table principal
tests. This is an internal step in the singleton case of AGIKMS, Corollary
D.1.3 (p. 180), using the restriction on even orthogonal tests of Remark
1.6.2(3) (pp. 22–23).

Fix a classical packet over a table key, a Whittaker datum and a `TableChart`
$H$ with the indicated branching, measure and surjectivity hypotheses. Let
$R$ be `tablePrincipalTests` using the given general linear identification
and the identity component identification of $H$. On the connected group
put $\pi h=(h+h\circ c^{-1})/2$ in the full even orthogonal case, where
$c$ is the involution in $H$. Put $\pi h=h$ in every other case.

`TableChart.projection` is this linear endomorphism. It is idempotent.
Whenever $f,h$ match in `R.projected` for this projection, the connected
lift of $h$ satisfies `ConnectedLabels.Reads` with the vector of connected
characters evaluated on $h$. Thus each fibre trace is the corresponding
connected trace times the component index. The projected matching relation
requires the lift to come from a fixed test. Existence of matching tests
and the principal character identity are separate matters.
