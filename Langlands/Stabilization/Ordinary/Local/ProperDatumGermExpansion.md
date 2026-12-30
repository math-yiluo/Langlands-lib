# The top germ at a proper elliptic Levi datum

In Arthur, *A stable trace formula I*, §6, pp. 83–84, (6.2)–(6.3)
determine the quasi-split form by subtraction. For a Levi datum whose
parameter is outside the fixed centre there is no identity ambient
parameter to remove from the sum. We combine this observation with
the individual transfer and regrouping in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.2.6,
(2)–(4), pp. 268–269. This gives a distributional version of the
expansion in Arthur, *A stable trace formula III*, §3, pp. 35–36,
after cancellation of the strictly intermediate terms of (3.6).

## Data

Work over a nonarchimedean local field of characteristic zero.
Take an inner quasi-split triplet, a source Levi $M$ in $X$, germ
centres $D,U$ and an invariant row $I$. Assume local induction for
comparison and comparison of germs in the given domains. Supply a
finite family `m` of intermediate pairs and an invariant expansion
at $D$ on equisingular inputs with middle sum `invariantMiddle m`
and top germ $g$ at $U$.

Let $E$ be a family of Levi transfers. Assume stable fibres with
`FibreGermMap` for each member and `RationalGermCuts` on the source.
Fix a member $e$ with $s_e$ outside `parameterCenter` of the Levi
dual group. Write $\tau$ for its dual transfer, $A$ for its ambient
data and $K$ for `equisingularNear` in the stable target parameters.
The centre set is the inverse image of the value of $D$ and the
permitted set is the inverse image of `equisingularValues`. Let $p$
be the ordinary Shalika projection in this target quotient at that
centre set.

Write $T$ for the sum of ambient dual transfers with `endoscopicFactor`
using the Levi datum's matrix centre index in the numerator. For the
stable rows $W_j$ at the ambient targets use their linear extensions
to the full dual. Assume `TargetGermCharts` for these extensions,
with proper parts $R_j$ and top parts $h_j$.

`ProperDatumGermRows` asks for a projection of the ambient parameters
to finite intermediate parameter sets with the prescribed ambient
indices. Eventually along $K$, there is a table $Y$ such that

* the transfer of $R_j(\delta)-W_j(p\delta)$ is the sum of the
  entries in column $j$ whose projected parameters are elliptic,
* for each intermediate Levi the row of $Y$ admits `LiftedGermRow`
  with lower weighted argument the endoscopic intermediate germ
  at $\tau\delta$.

These lifts describe the fibres by the ambient parameters of the
intermediate comparison inputs, with their indices and transferred
stable evaluations. Constructing the projection and lifts is a
geometric hypothesis.

## Result

`ProperDatumGermExpansionStatement` asserts that the selected
ambient parameters all lie outside the ambient parameter centre.
Put $S=I\circ\tau-T(W)$ and $h=g\circ\tau-T(h_j)$, as in
`properDatumIntegral` and `properDatumGerm`. Then $h$ takes values
supported at $U$, and for each fixed ambient test $f$ eventually on
$K$ one has
\[
  S(\delta)(f)=h(\delta)(f)+S(p\delta)(f).
\]
This argument uses only the individual ambient rows for $e$. It
requires no factorization of the ambient family of weighted sums
through ordinary transfer. Realization of the rows by Arthur's
ordinary data and vanishing of the top term on a prescribed test
space are separate issues.
