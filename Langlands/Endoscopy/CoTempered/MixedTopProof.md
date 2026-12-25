# Proof of the top-length comparison for the marked mixed member

The theorem `mixedTop` proves [MixedTopStatement](MixedTop.md), the construction of the data `MixedLabel.AtTop` used in the Jacquet argument of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §7.6, Lemma 7.6.2, when the GL block lies on the line of the chain and its length $n$ (`c.X.D.b`) is at least the top length $t$. The proof below is the Lean proof; it only unpacks the hypotheses of the statement.

Write $D$ for the negative derivative model `JacquetNegative`, $M$ for the positive comparison `MixedTop.Positive`, $\rho$, $d$, $t$, $m$ for the line and the bottom length, top length and multiplicity of the chain `C`, and $\sigma'$ for the reduced tempered label `I.E.occ a.1`. The witnesses of `MixedLabel.AtTop` are the prime, field, topological data, cuspidal datum, origin `D.x`, operators `D.N` and permutation `D.U` of $D$; the restriction of the negative extraction model `D.H` to lengths at least $t$; the head $J$ = `JacquetHead.project S D.line n D.z m₀` of the inducing standard module of the smaller marked summand; the shift `D.z`; the operators `M.G` and `M.Q`; and the offset identity `D.offset`. Four conditions remain.

## The two negative strings

The permutations `D.U` and `I.run.U` have the same inverse: on every class, `D.action` and `I.source` both send it to its image under the duality of the swap `I.swap`.

For the first string, the identification of the residual quotient (`A.J.residual` of the marked label equals `A.F.quotient a.1`), the inverse identification `I.inverse` and the involution `I.P.dual ∘ A.J.residual = id` show that the inverse permutation sends the marked quotient on the smaller residual key to the label of the selected occurrence `sel.occ` on `p.residual`. That label is the inducing member of the marked summand, and `mark.hnt.standard₀`, rewritten by `U.inducing` and `mark.inducing`, describes it as the standard module with positive multisegment $m_0$ over a tempered representation. The embedding hypothesis turns this into an embedding into the opposite induction, and `D.read` gives `D.H.rel J` at this class.

For the second string, the identification of the ambient quotient and the second inverse identification send the marked ambient quotient on `y` to the matched label of the marked summand on `x`. `mark.hnt.isStandardModule`, rewritten by `U.ambient`, `mark.ambient` and the equalities of the two GL lengths with those of `c.X.D.factors`, describes it as the standard module with multisegment `m₀.hnt mark.ρ a b`. Again the embedding hypothesis and `D.read` give `D.H.rel` at the projection of this multisegment. Since `mark.ρ = c.mark.ρ`, the dual of `mark.ρ` lies on `D.line` (`D.gl`), and the first GL length of the original case is one (`c.X.gl`), `JacquetHead.project_hnt` rewrites the projection as $J$ plus `MixedPoints.doubled D.z (n/2)`, the doubled string.

## The Aubert derivatives above $t$

For $e \ge t$ one has $e \ge d \ge 2$ (`C.dt`, `C.hd`), so `D.commute e` gives `ECR.AubertDerivative D.U (D.N e) (T.jac c.X.block e)`, and `c.X.block = C.ρ` rewrites the block.

## Absence in the reduced base

The private lemma `MixedTop.absent` uses the balance of multisets supplied by `MixedReplacementStatement` for the shifted replacement `MixedShift.replacement`:

$$\mathrm{base} + \bigl((m-1)\cdot(\rho,d) + (\rho,t)\bigr) = \phi_0 + \begin{cases} (m-2)\cdot(\rho,d-2) & d>2,\\ 0 & d=2.\end{cases}$$

It is the second conclusion of `MixedReplacementStatement`, applied with all dimensions equal to one and no restriction on the lengths. Its hypotheses are the positivity of the lengths of `c.blocks`, the self-duality of all blocks, $2 \le d \le t$, the parity of $t$, the count $m = (m-2)+2$ of $(\rho,d)$ in $\phi_0$ (with $m > 1$ in case (c)) and the presence of $(\rho,t)$. Count $(\rho,e)$ for $e \ge t$ with $e \equiv d \pmod 2$. The lower term contributes nothing since $e > d-2$. If $e > t$, the count in $\phi_0$ vanishes by the chain condition `C.absent`, so the count in the base vanishes. If $e = t > d$, $\phi_0$ contains $(\rho,t)$ once (`C.single`), and the singleton on the left accounts for it. If $t = d$, $\phi_0$ contains $(\rho,d)$ exactly $m$ times and the left side removes $(m-2)+1+1 = m$ copies. In each case $(\rho,e)$ is absent from the base.

The selected fiber gives `sel.param`: the parameter of `I.E.occ sel.j` is the tempered base of the replacement. Since `TableOcc.param` depends only on the key of an occurrence, the same equation holds for $\sigma'$, and the lemma gives the condition `absent` of `MixedDescent.Data`.

## The descent data

The remaining conditions of `MixedDescent.Data` are as follows.

* `base`: the standard quotient `I.F.quotient a.1` occurs once in its standard module (`MixedHead.Family.once`), so `I.factors` together with `A.F = I.F` gives a nonzero coefficient of `I.L`.
* `induced`: `L.preserves a` identifies the matched label, and `M.inner` gives the coefficient of `M.G n` at that summand.
* `head`: the ambient standard quotient occurs once in its standard module (`A.V.once`), and `M.standard` applies.
* `member`: the private lemma `MixedTop.containsDual`, applied to `A.J`, the character independence `A.independent` at `y` and `M.outer`, followed by the two quotient identifications. In that lemma the image under `J.ambient` of the matched label lies in the summands of the dual induction by `N.preserves` and `MixedAubert.Comparison.summands_eq`, and `Contains` gives the nonzero coefficient.
* `param`: `M.param`.
* `top`: the table supplies the top derivatives at blocks present in the parameter (`I.T.top`), for $e \ge d \ge 2$. The decidable-equality instance on `W` is identified with the given one by subsingletonness.
* `bound`: `D.positive` at $\sigma'$, for $e \ge t \ge d \ge 2$, after rewriting `c.X.block = C.ρ`.
* `pair`, `divided`, `commute` and `endpoint`: `M.pair`, `M.divided`, `M.commute`, and `M.endpoint` at the occurrence `a.1`.
