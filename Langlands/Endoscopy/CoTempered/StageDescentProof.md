# Stage maps from normalized intertwining operators

The theorem `Langlands.Endoscopy.CoTempered.stageDescent` proves
[`StageDescentStatement`](StageDescent.md). Given a `StageRealization D I O`
for one stage $D=O\circ I$, the proof constructs an element of
[`StageMaps D I O`](StagePaths.md). The key is to use the same view of the direct
induction for two purposes. In that view each inner reflection acts on the
second tensor factor, and each outer inclusion acts on that factor by the
specified intermediate embedding.

These are the two reflection cases in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §6.2, proof of Lemma 6.2.1, pp. 104–105
(`agikms-2410-13504-v3`, `2410.13504.tex`, lines 7672–7697). The authors
apply Kaletha–Mínguez–Shin–White, *Endoscopic classification of representations:
inner forms of unitary groups*, §2.7, Lemma 2.7.2 (`kmsw-1409-3731`, `chap2.tex`,
`lem:lirdesc2`). The latter lemma gives the identity with an induced operator
when the Weyl representative lies in the outer Levi. Here the realization
supplies the analytic hypotheses on the normalized operators, the identifications
of the section spaces and the compatibility of the extensions. The conclusion
concerns the operators before passing to scalars on irreducible constituents.

## Inner reflections

Fix a class $c$ in the bottom packet and let $X$ be its `StageView`.
`StageView.view_apply` reads a section through `X.bridge` and then applies
`X.product.view`. Both maps are injective, giving `StageView.view_injective`.

For an inner reflection, `Λ` realizes the direct operator $a$ and `Φ` realizes
the corresponding inner operator $b$ on the second factor. The lemma
`StageView.InnerLine.SecondFactor.view_op` proves

$$
  X.\mathrm{view}(af)(x)=(\mathrm{id}\otimes b)\,X.\mathrm{view}(f)(x).
$$

First apply `NormalizedStepStatement` to `Λ` with the same refinement as
source and target. This gives $R_0=\mathrm{induce}(J_0)$. By `Λ.op`, applying
$X.\mathrm{bridge}$ to $af$ therefore gives the composite of the induced
$J_0$ followed by the induced extension $\iota(\kappa)$, applied to
$X.\mathrm{bridge}(f)$.

Next let $A$ and $A'$ be the tensor identifications `(Φ.product 0).equiv` and
`(Φ.product' 0).equiv`. Applying `ProductLevi.SecondNormalizedStatement` to
`Φ.line` with the measure, normalizer and region of `Λ` gives

$$
  J_0 A=A'(\mathrm{id}\otimes J_{2,0}).
$$

The proof rewrites the view of the composite by `ProductLevi.view_induce`
twice. It uses `Φ.compatible` for the extension and the displayed identity for
$J_0$. The starting identification differs from that of $X$ by
$\mathrm{id}\otimes\mathrm{start}^{-1}$, by `Φ.initial` and `StageView.view_start`.
Thus the composite on the second factor is
$\mathrm{extension}\circ J_{2,0}\circ\mathrm{start}^{-1}$. The proof combines
the three tensor maps by `TensorProduct.map_comp` and identifies this composite
with $b$ by linear extensionality applied to `Φ.factor`.

For the first factor, induction from the whole group is identified with the
representation space by the linear equivalence $e$ given by
`Induction.smoothInducedTopLinearEquiv`. By `firstTop_apply`, `firstTop` acts
on the view at each point by $e\otimes\mathrm{id}$. Injectivity follows from
`LinearEquiv.rTensor` and `view_injective`. The lemma `firstTop_op` uses
`TensorProduct.map_comp` to commute the change in the first factor past the
action of $b$ on the second.

## Final reflection

For an intermediate occurrence, let $i_0$ be the map `left.includeImage` in
the fiber at zero of its `MainDiagram.OuterLine`. The intertwining map
`MainDiagram.OuterLine.incl` is

$$
  \mathrm{bridgeP}^{-1}\circ i_0\circ\mathrm{bridgeQ}.
$$

`MainDiagram.OuterLine.stageInclusion` uses the injectivity of these three
maps and the field `values` to obtain the required inclusion with the specified
values in the staged view. For `StageInclusion.last`, the second conclusion of
`MainDiagram.OuterDescentStatement` applied to the extensions and their
compatibility gives

$$
  e_D B_0 i_0 = i_0 e_O M_0,
$$

where $B_0$ and $M_0$ are the fine and maximal operators at zero. The proof
uses `opP` and `opQ` and cancels each bridge with its inverse. This gives
$a(\mathrm{incl}(f))=\mathrm{incl}(bf)$ for the direct and outer final
reflections $a$ and $b$.

## Assembly

`stageDescent_of_steps` takes the three operator statements as hypotheses.
It keeps the block equalities and the GL representation of the realization.
For each bottom occurrence `d` it uses `firstTop` at `S.packet.label d`,
`firstTop_injective` for `faithful` and `firstTop_op` for `descend`. For each
intermediate occurrence it uses `stageInclusion` for `outer`. This supplies
all fields of `StageMaps`.

`stageDescent` discharges those hypotheses with
[`GenericIntertwining.normalizedStep`](../GenericIntertwining/NormalizedStepProof.md),
[`GenericIntertwining.ProductLevi.secondNormalized`](../GenericIntertwining/ProductLeviSecondFactorProof.md)
and [`MainDiagram.outerDescent`](OuterDescentProof.md). The theorem preserves
all twelve independent universe parameters of `StageDescentStatement`.
