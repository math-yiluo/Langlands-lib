# Evaluating central representatives on affine tests

`Langlands.Ngo.Local.eval_on_arc` keeps the sections supplied by
[`TwistedArcCentreStatement`](TwistedArcCentre.md) with its premise
[`GeometricArcCentreStatement`](GeometricArcCentre.md). In particular,
their reductions still meet every rational component. The additional
conclusion is a character formula on every affine test with compatible
outer section, before introducing the line twist.

For the section indexed by $\psi$, the twisted arc statement gives a
point $t$ of the split torus over $F$ with central image in the ambient
group. In the split frame the ambient element of the section is the
pullback of that image along $\ell$. For a test $i$, `restrict_group`
combines `Cameral.Fibre.point_natural` with naturality of the split group
frame. The ambient element on the test is therefore the pullback along
$\ell\circ i$. Its centrality follows by restriction in the centre
subfunctor.

`eval_at_point` now applies
[`CentralFrameEvaluationStatement`](../CentralFrameEvaluation.md) in the
frame on the test. Naturality of `Gm.pointsEquiv` and `eval_constant`
identify the resulting unit with the pullback of the split character value
at $t$. Given $m\in L.X$, choose a character mapping to $m$ under
`e.weightEquiv`. The prescribed value of this character at $t$ is
$\psi([m])$, with $[m]$ the class modulo the root lattice.
