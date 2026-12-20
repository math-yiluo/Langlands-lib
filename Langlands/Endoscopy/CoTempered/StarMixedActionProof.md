# Scalar action on the selected mixed summand

`starMixedAction` proves [StarMixedActionStatement](StarMixedAction.md). It transfers the scalar local intertwining relation `R.Acts p N` to the marked inclusion `X.incl` in the binary induction. The application is to the smaller summand $\pi'\subset I_{P'}(\pi'_{M'})$ in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §7.6, p. 133, and Corollary 6.5.2 and Remark 6.5.3, pp. 118–119. The scalar relation is a hypothesis here. Its deduction from the distributional relation (A-LIR) is a separate step.

## Identifying the summand and scalar

Fix the occurrence $y$ in `N` and let $c$ be the residual class of its first coordinate. Since `T.one` gives a single GL block, `p.flipAll` is the reflection. The equalities `T.ambient` and `atY.ambient` identify the marked member `X.ambient` with `StarMember.ofKey B x (N.matchOcc y)`. The first conjunct of [StarSummandStatement](StarSummand.md) then gives

$$
\lambda = X.\mathrm{ambientValue}
 = B.\mathrm{sign}\ x\ (N.\mathrm{matchOcc}\ y)\ (p.\mathrm{component}\ p.\mathrm{flipAll}).
$$

The helper `change_model` first substitutes the equality of marked members. It can then turn `atY.induction` into an equality of inducing data and, after this substitution, `atY.paired` into an equality of endomorphisms. Thus `M.paired` is the full self-map of `R.blockOp` for the reflection and $c$, including the paired extension. The equality `N.preserves y` identifies the ambient label with the summand label used by `R.Acts p N`.

## Transporting the action

Let $F$ be `R.blockInd p T.one T.j c`, from the presentation induction to the binary induction. Write $A$ and $A'$ for their respective self-maps for the reflection. The last conjunct of [OneBlockStatement](OneBlock.md) gives $A'F=FA$. For any intertwiner $\iota$ from the summand model to the binary induction, `transfer_action` applies `R.Acts p N` at `p.flipAll` and $y$ to $F^{-1}\circ\iota$. By linearity of $F$,

$$
 A'(\iota v)=F\bigl(A(F^{-1}(\iota v))\bigr)
 = F\bigl(\lambda\, F^{-1}(\iota v)\bigr)=\lambda\,\iota v.
$$

Taking $\iota$ to be `X.incl` gives `M.Acts`. Quantification over all intertwiners lets the proof use this inclusion directly, without identifying it with a map from a packet splitting or assuming multiplicity one.
