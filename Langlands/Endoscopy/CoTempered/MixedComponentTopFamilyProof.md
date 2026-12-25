# Proof of the top-length comparison for the marked mixed member with component-tempered input

The theorem `mixedComponentTopFamily` proves [MixedComponentTopFamilyStatement](MixedComponentTopFamily.md). That statement constructs the data `MixedLabel.AtTop` used in the Jacquet argument of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §7.6, Lemma 7.6.2. It covers the case where the GL block lies on the line of the chain and its length $n$ (`c.X.D.b`) is at least the top length $t$. The residual standard family comes from `MixedComponentSelect.FamilyInput` and the positive comparison from `MixedComponentTop.FamilyPositive`. The proof only unpacks the hypotheses of the statement. It is the argument of the proof `mixedTopFamily` of `MixedTopFamilyStatement`. It uses only the fields `T`, `swap`, `run`, `source`, `P`, `inverse`, `F`, `E`, `L` and `factors` of `MixedComponentSelect.FamilyInput`, which have the same form as the fields of the same names of `MixedSelect.FamilyInput`; the field `tempered`, which confines the temperedness test to the group of `y` and to standard degree greater than two, is not used. The fields of `MixedComponentTop.FamilyPositive` have the same form as those of `MixedTop.FamilyPositive`. The two private lemmas `MixedComponentTop.absent` and `MixedComponentTop.containsDual` of this module repeat the private lemmas `MixedTop.absent` and `MixedTop.containsDual` of `MixedTopFamilyProof`, which cannot be imported.

Write $D$ for the negative derivative model `JacquetNegative` and $M$ for the positive comparison `MixedComponentTop.FamilyPositive`. Write $\rho$, $d$, $t$, $m$ for the line, bottom length, top length and multiplicity of the chain `C`, and $\sigma'$ for the reduced tempered label `I.E.occ a.1`. The witnesses of `MixedLabel.AtTop` are the following:

* the prime, field, topological data and cuspidal datum of $D$, its origin `D.x`, its operators `D.N` and its permutation `D.U`;
* the negative extraction model `D.H` restricted to lengths at least $t$;
* the head $J$ = `JacquetHead.project S D.line n D.z m₀` of the inducing standard module of the smaller marked summand, and the shift `D.z`;
* the operators `M.G` and `M.Q`;
* the offset identity `D.offset`.

Four conditions remain.

## The two negative strings

The permutations `D.U` and `I.run.U` have the same inverse. On every class, `D.action` and `I.source` both send it to its image under the duality of the swap `I.swap` (`JacquetHead.Action`).

For the first string, combine three facts: `A.J.residual` sends the marked label to `A.F.quotient a.1`, the inverse identification `I.inverse` holds, and `I.P.dual ∘ A.J.residual` is the identity. Together they show that the inverse permutation sends the marked quotient on the smaller residual key to the label of the selected occurrence `sel.occ` on `p.residual`. That label is the inducing member of the marked summand. `mark.hnt.standard₀`, rewritten by `U.inducing` and `mark.inducing`, describes it as the standard module with positive multisegment $m_0$ over a tempered representation. The embedding hypothesis turns this into an embedding into the opposite induction, and `D.read` gives `D.H.rel J` at this class.

For the second string, the identification of the ambient quotient and the second inverse identification send the marked ambient quotient on `y` to the matched label of the marked summand on `x`. The hypothesis `mark.hnt.isStandardModule` describes this label as the standard module with multisegment `m₀.hnt mark.ρ a b`. To get this form, rewrite it by `U.ambient`, `mark.ambient` and the equalities of the two GL lengths with those of `c.X.D.factors`. Again the embedding hypothesis and `D.read` give `D.H.rel` at the projection of this multisegment. Three facts let `JacquetHead.project_hnt` rewrite this projection as $J$ plus the doubled string `MixedPoints.doubled D.z (n/2)`:

* `mark.ρ = c.mark.ρ`;
* the dual of `c.mark.ρ` lies on `D.line` (`D.gl`);
* the first GL length of the original case is one (`c.X.gl`).

## The Aubert derivatives above $t$

For $e \ge t$ one has $e \ge d \ge 2$ (`C.dt`, `C.hd`). So `D.commute e` gives `ECR.AubertDerivative D.U (D.N e) (T.jac c.X.block e)`, and `c.X.block = C.ρ` rewrites the block.

## Absence in the reduced base

The private lemma `MixedComponentTop.absent` uses the balance of multisets that `MixedReplacementStatement` supplies for the shifted replacement `MixedShift.replacement`:

$$\mathrm{base} + \bigl((m-1)\cdot(\rho,d) + (\rho,t)\bigr) = \phi_0 + \begin{cases} (m-2)\cdot(\rho,d-2) & d>2,\\ 0 & d=2.\end{cases}$$

This balance is the second conclusion of `MixedReplacementStatement`, applied with all dimensions equal to one and no restriction on the lengths. The hypotheses checked are:

* the lengths of `c.blocks` are positive and all blocks are self-dual;
* $2 \le d \le t$, with $t \equiv d \pmod 2$;
* $\phi_0$ contains $(\rho,d)$ exactly $m = (m-2)+2$ times (with $m > 1$ in case (c));
* $\phi_0$ contains $(\rho,t)$.

Count $(\rho,e)$ for $e \ge t$ with $e \equiv d \pmod 2$. The lower term contributes nothing since $e > d-2$. There are three cases:

* If $e > t$, the count in $\phi_0$ vanishes by the chain condition `C.absent`, so the count in the base vanishes.
* If $e = t > d$, $\phi_0$ contains $(\rho,t)$ once (`C.single`), and the singleton on the left accounts for it.
* If $t = d$, $\phi_0$ contains $(\rho,d)$ exactly $m$ times and the left side removes $(m-2)+1+1 = m$ copies.

In each case $(\rho,e)$ is absent from the base.

The selected fiber gives `sel.param` (a field of `MixedComponentSelect.FamilySelected`): the parameter of `I.E.occ sel.j` is the tempered base of the replacement. Since `TableOcc.param` depends only on the key of an occurrence, the same equation holds for $\sigma'$. The lemma then gives the condition `absent` of `MixedDescent.Data`.

## The descent data

The remaining conditions of `MixedDescent.Data` are as follows.

* `base`: the standard quotient `I.F.quotient a.1` occurs once in its standard module (`MixedHead.Family.once`). So `I.factors` together with `A.F = I.F` gives a nonzero coefficient of `I.L`.
* `induced`: `L.preserves a` identifies the matched label, and `M.inner` gives the coefficient of `M.G n` at that summand.
* `head`: the ambient standard quotient occurs once in its standard module (`A.V.once`), and `M.standard` applies.
* `member`: apply the private lemma `MixedComponentTop.containsDual` to `A.J`, the character independence `A.independent` at `y` and `M.outer`, then the two quotient identifications. In that lemma, `N.preserves` and `MixedAubert.Comparison.summands_eq` show that the image under `J.ambient` of the matched label lies in the summands of the dual induction, and `Contains` gives the nonzero coefficient.
* `param`: `M.param`.
* `top`: for $e \ge d \ge 2$, the table supplies the top derivatives at blocks present in the parameter (`I.T.top`). The decidable-equality instance on `W` is identified with the given one because such instances form a subsingleton.
* `bound`: `D.positive` at $\sigma'$, for $e \ge t \ge d \ge 2$, after rewriting `c.X.block = C.ρ`.
* `pair`, `divided`, `commute` and `endpoint`: `M.pair`, `M.divided`, `M.commute`, and `M.endpoint` at the occurrence `a.1`.
