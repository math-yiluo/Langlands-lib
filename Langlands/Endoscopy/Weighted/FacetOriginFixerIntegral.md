# Integrality of the full fixer after a torus shift

`Langlands.Endoscopy.Weighted.Facet.originFixerIntegral` proves
[`OriginFixerIntegralStatement`](FacetOriginReduction.md) for all five
universe parameters. Given a chart `C`, a model `M : C.OriginModel S` and
`hh : C.Shift v h`, it gives `C.fixer v ≤ M.integral h`. This is the
integrality step in the reduction map of [FacetOriginModel](FacetOriginModel.md).
It uses the supplied model and shifting point without any further assumptions
on the residue characteristic or the position.

Write $K=F^{\mathrm{sep}}$, $t=\texttt{C.point}\ h$ and let $g_K$ be the
geometric image of $g\in\texttt{C.fixer}\ v$. The criterion
`M.mem_integralPoints` gives two tests for the section corresponding to
$t g_K t^{-1}$.

## Character values

`sectionsEquiv_geometricPoint` identifies the section corresponding to $g_K$
with `rationalExtend F K C.G g`. After moving the two inverse equivalences
in `sectionsEquiv` across the equality, this is
`GaloisPointComparison.affineBaseChangeEquiv_rationalExtend`.
Since character evaluation is multiplicative with commutative target,
the factors from $t$ and $t^{-1}$ cancel.

For a character $\chi$ of the base change to $K$, `Chart.fixer_character_integral`
considers $f=\chi\circ\mathrm{rationalExtend}$. The field inclusion is an
isometry for the spectral norm. Hence `continuous_rationalExtend` and
`continuous_rationalCharacterEval` make $f$ continuous for the canonical
rational point topologies. The full fixer is compact by
[`FixerTopology.isCompact_fixer`](FacetFixerTopologyProof.md) applied to
`BruhatTits.RationalPoints.adjointEntryBoundedness`. This step uses the
zero valuation height and the preservation of the geometric filtration
built into the full fixer.

Consequently $\|f\|$ is bounded above on the fixer. Every $g^n$ belongs to
the fixer, so $\|f(g)\|^n=\|f(g^n)\|$ stays bounded, forcing
$\|f(g)\|\le 1$. By `FixerTopology.le_ord_iff` at zero and
`mem_sepClosureIntegers_iff_addValuation`, this is integrality in
`sepClosureIntegers F`.

## Preservation of the lattice

Write $B_{v,d}(X)$ for `C.splitBound v d X`. The lemma
`Chart.Shift.splitBound_iff` proves for every rational depth $d$ that
\[
  B_{0,d}(\operatorname{Ad}(t)X)\ \Longleftrightarrow\ B_{v,d}(X).
\]
Indeed, [`Chart.adjoint_point_expand`](FacetRadicalProof.md) leaves the
toral coordinates unchanged and multiplies the coordinate $z_a$ of root
$\alpha_a$ by its character value at $h$. By `hh` and
`TameFrame.addValuation_power` that multiplier has valuation $v(\alpha_a)$.
The bound at the origin therefore reads
$ d\le\operatorname{ord}(z_a)+v(\alpha_a) $. Cancelling the finite shift
on both sides gives exactly the bound $d-v(\alpha_a)\le\operatorname{ord}(z_a)$,
including when $z_a=0$.

Finally put $Y=\operatorname{Ad}(t^{-1})X$. The shift equivalence at depth
zero converts the bound on $\operatorname{Ad}(t g_K t^{-1})X$ to
$B_{v,0}(\operatorname{Ad}(g_K)Y)$. The fixer property makes this equivalent
to $B_{v,0}(Y)$. Applying the shift equivalence again gives $B_{0,0}(X)$,
which completes the second test.
