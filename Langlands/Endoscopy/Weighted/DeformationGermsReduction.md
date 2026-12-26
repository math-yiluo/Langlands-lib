# Ordinary unit germs from the two deformations: reduction to the deformed sum

The module `Langlands.Endoscopy.Weighted.DeformationGermsReduction` derives
[`DeformationGermsStatement`](DeformationGerms.md) from `UnitSumStatement`,
the second conjunct of [`UnitDeformationStatement`](UnitDeformation.md).

- `WeightedDescent.compactValue_of_originalOrbits` turns the hypothesis
  `WeightedDescent.OriginalOrbits shift γ H` into the compact value
  `CompactValue S (W.deformation shift γ H) ((W.form H).r γ)` on the
  original center.
- `WeightedDescent.FlatData.orbitCharts_of_inducedOrbits` turns the
  hypothesis `P.InducedOrbits shift γ H L` into `P.OrbitCharts shift γ H L`.
- `deformationGerms_of : UnitSumStatement.{t,m,e,x,y,z} →
  DeformationGermsStatement.{u,v,t,s,e,m,x,y,z}` combines the two with the
  fourth conjunct `UnitGermsStatement` of `unitRealization`
  ([UnitRealizationProof](UnitRealizationProof.md)).

This file does not prove `UnitSumStatement`. The two lemmas and
`deformationGerms_of` take it as a hypothesis, in the universes of the
`unitTerms` that appear in `DeformationGerms`.

## The original center

Fix an orbital generator $\gamma$ and an ambient Levi $H$, and write $J_H$ for
`(W.form H).r`. The hypothesis `OriginalOrbits shift γ H` concerns a family
indexed by `Option (W.diagram.Term H)`.

- The index `none` is the original orbit. Its coefficient is the constant $1$
  and its value is $a\mapsto J_H(\mathrm{shift}(a)\gamma)$.
- The index `some l` is the term $l$ of the diagram. Its coefficient is the
  basis sum $c_l$ = `W.coefficient γ (W.diagram.larger H l)` and its value is
  the induced form `W.inducedForm H l` on the induction of
  $\mathrm{shift}(a)\gamma$ to `W.diagram.larger H l`.

The hypothesis asks that this family lies in the complex span of
`unitTerms S k` for these coefficients $k$, and that $J_H(\gamma)$ is the
`limUnder` of `W.deformation shift γ H` along `𝓝[positions F S] 1`.

Under `SeparatesConstants F S` in characteristic zero, `UnitSumStatement`
gives `CompactValue S f u` for $f=\sum_o k_o J_o$ and $u=\mathrm{limUnder}\,f$.
Splitting off the index `none` (`Fintype.sum_option`) gives
$$
f(a)=J_H(\mathrm{shift}(a)\gamma)+\sum_l c_l(a)\,
  J_l\bigl(\mathrm{induce}(\mathrm{shift}(a)\gamma)\bigr),
$$
which is `W.deformation shift γ H a` by definition. Hence
$u=J_H(\gamma)$ by the hypothesis, and the compact value of $f$ is the
required one.

## The second center

The hypothesis `P.InducedOrbits shift γ H L` contains the equisingular orbit
rows, the `InducedFamily` $Q$ with basis sums $k_R$ on the second center, the
restricted bases, the restricted roots and the slices. These are the first
components of `P.OrbitCharts shift γ H L`, and the proof passes them on
unchanged.

For the last component fix an induced generator $\eta_i$. Let $T$ be the
finite set of $R$ with $L\le R\le H$ and let
$J_R(b)=$ `(P.J R H).r (Q.up R (Q.translate b (Q.η i)))`. The hypothesis
asks that the family $(J_R)_{R\in T}$, indexed by the subtype of $T$, lies in
the complex span of `unitTerms Q.roots` for the coefficients $k_R$, and that
`(P.J L H).r (Q.η i)` is the `limUnder` of $b\mapsto\sum_{R\in T}k_R(b)J_R(b)$
along `𝓝[positions F Q.roots] 1`.

`UnitSumStatement` is applied on the second center: the torus is
`Torus F Q.K`, the characters are `Q.roots`, and the separation of constants
is the field `Q.separates` of `InducedFamily`. It gives the compact value of
the sum over the subtype of $T$ at its `limUnder`. `Finset.sum_subtype`
identifies that sum with the sum over $T$, which is the filtered sum
`∑ R with L ≤ R ∧ R ≤ H` of `OrbitCharts`. The hypothesis identifies the
`limUnder` with `(P.J L H).r (Q.η i)`.

## Assembly

`P.UnitOrbits shift` consists of `OriginalOrbits` for every generator and
every $H$, of `InducedOrbits` at every $L$ = `W.diagram.larger H l`, and of
the condition that the shifts of the generators lie in the geometric span
`W.space`. The two lemmas give the compact values and the orbit charts.
These and the third condition are the three hypotheses of
`UnitGermsStatement`. Its conclusion gives `W.CompactReduction shift`, which
is not used, `W.Realizes (W.form W.top) shift coordinateRadius` and the
expansion of `(W.form W.top).r` on `W.space` with constant term the
unshifted value. With the compact values and the orbit charts these are the
four conjuncts of `DeformationGermsStatement`.

## Relation to the source

The statement page [DeformationGerms](DeformationGerms.md) locates the
deformation, the two-center argument and their use in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5, II.1.7 and
II.4.7. The proof above uses only `UnitSumStatement`, the definitions of the
deformation and of the orbit charts, and `UnitGermsStatement`.
