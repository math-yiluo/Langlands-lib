# The regular weighted integral in two Haar frames: proof

`Langlands.Endoscopy.Weighted.Unramified.unitEvaluation` proves
[`UnitEvaluationStatement`](UnitEvaluation.md). It is the conjunction of
`unitTest`, `unitMeasures` and `unitSpan`, which prove the three parts
`UnitTestStatement`, `UnitMeasuresStatement` and `UnitSpanStatement`. The
proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

Write $B$ for the twisted space `R.space`, $K$ for the subgroup
`R.measure.K` of the normalized measure and $\delta$ for the chosen point
`R.point`, so that the chosen coset `R.coset` is $K\delta$, the image of $K$
under the chart $k\mapsto k\delta$.

## The unit test

*Existence.* The unit with subgroup $K$ and origin $\delta$ needs
$K\delta=\delta K$. By `TwistedSpace.right_eq_left_ad`,
$\delta k=\operatorname{ad}(\delta)(k)\,\delta$, so
$\delta K=\operatorname{ad}(\delta)(K)\,\delta$. The field
`Ordinary.normalizes` states $\operatorname{ad}(\delta)(K)=K$ as subgroups.
Taking underlying sets (`Subgroup.coe_map`) gives $\delta K=K\delta$.

*Every unit gives the same test.* Let $U$ be a unit with subgroup $K$ and
origin $k_0\delta$ in $K\delta$. Its test is the indicator of $K(k_0\delta)$.
Since $k(k_0\delta)=(kk_0)\delta$ and $k\mapsto kk_0$ is a bijection of $K$,
we get $K(k_0\delta)=K\delta$. So the test is the indicator of the chosen
coset.

*Regularity.* The chart at $\delta$ is the homeomorphism
`TwistedSpace.chartHomeomorph` because $B$ is topological, and $K\delta$ is
the image of $K$ under it. An open subgroup is closed
(`Subgroup.isClosed_of_isOpen`), so $K$ is clopen and compact, and so is
$K\delta$. The indicator of a clopen set with value $1$ is locally constant:
it is the function underlying `LocallyConstant.indicator` of the constant
function $1$. It has compact support by `HasCompactSupport.intro'`, since it
vanishes off the compact closed set $K\delta$.

## The measures

Let $(dg,dh,\nu)$ and $(dg',dh',\nu')$ be two `UnitQuotientMeasures` frames
for the same unit and subgroup $H$, and let $C$ be a compact open subgroup
of $H$ with $dh(C)=dh'(C)$.

*Haar uniqueness.* For a locally compact, second countable group, two Haar
measures $\mu,\mu'$ differ by the factor `Measure.haarScalarFactor`
(`Measure.isMulLeftInvariant_eq_smul`). If they agree on a compact open
subgroup, its measure is positive because it is open and contains $1$, and
finite because it is compact, so the factor is $1$
(`ENNReal.mul_eq_right`) and $\mu=\mu'$. This is applied to $dg,dg'$ on
the subgroup of the unit, where both have mass $1$, and to $dh,dh'$ on $C$.
For the second application $H$ is closed in $G$, so it is locally compact
(`IsClosed.locallyCompactSpace`) and second countable.

*Quotient measures.* Now $\nu$ and $\nu'$ are both compatible with the same
pair $(dg,dh)$. The group $G$ is σ-compact and $dh$ is a Haar measure, so
`exists_continuous_isNormalizingFunction` gives a normalizing function
$\rho$ for $(H,dh)$. By `IsCompatible.eq_map_withDensity` both quotient
measures equal the image of $\rho\,dg$ in $H\backslash G$, so $\nu=\nu'$.

## Agreement on the span

The pairs $(\gamma,z)$ with $R.r(\gamma)=z$ form the graph of the linear
form $R.r$, a complex submodule (`LinearMap.graph`). It therefore suffices
to show that this submodule contains every pair presented by
`IsUnitEvaluation` (`Submodule.span_le`).

Take such a presentation, with unit $U$, frames $(R.\mu,dh,\nu)$ and
$(dg,dh',\nu')$ and compact open subgroup $C$. By the first part the unit
test of $U$ is the indicator of the chosen coset and is locally constant
with compact support. Hence the regular formula applies to it:
$$
 R.r(\gamma)=R.J(R.\mu,\mathbf 1_{K\delta})(\gamma)
 =|D(\sigma)|_F^{1/2}\int_{H\backslash G}\varphi\,d\nu,
$$
where $\varphi$ is `twistedIntegrand` of the unit test. By the second part
$\nu=\nu'$, and the right side becomes `twistedUnitIntegral` in the second
frame, which is $z$ by definition.
