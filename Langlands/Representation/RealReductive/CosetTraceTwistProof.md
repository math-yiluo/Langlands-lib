# Character twists of integrated coset traces

`Langlands.RealReductive.cosetTraceTwist` proves
`CosetTraceTwistStatement` for the given measure on the subgroup $H$.
Write $\pi(g)=P(g,1)$, $\sigma(g)=Q(g,1)$, $f_\chi(g)=\chi(g,1)f(g)$ and
$z=\chi(1,a)$. The result compares the trace for $Q$ at $f$ with the trace
for $P$ at $f_\chi$ on the same coset.

## The two operators

Take the trace-class operator $T$ supplied by `HasTraceOn` for $\pi$ at
$f_\chi$. The factorization $(g,a)=(g,1)(1,a)$ puts the component operator
on the right. Evaluating the given vectorwise integral at $P(1,a)x$ gives
both integrability and the formula

$$
 Sx = T P(1,a)x = \int_H f_\chi(g)\,\pi(g)P(1,a)x\,d\mu(g).
$$

By `isTraceClass_precomp`, $S$ is trace class. Its trace is the witness $c$
for the first `HasTwistedTraceOn`. The ordinary trace value of $T$ plays no
role in choosing $c$.

Set $B=ze:V\to W$ and $C=e^{-1}:W\to V$. The proof takes $BSC$ as the
second operator. `operatorTraceCyclicity` immediately gives its trace class
and moves $B$ to the right, even when the two Hilbert spaces belong to
different universes. Since $CBx=zx$, linearity gives $SCB=zS$. Thus
`operatorTrace_smul` finishes the trace calculation

$$
 \operatorname{tr}_W(BSC)=\operatorname{tr}_V(SCB)
 = z\operatorname{tr}_V(S)=zc.
$$

To verify the integral for this operator, write any $y\in W$ as $ex$.
Apply the intertwining hypothesis first at $(1,a)$ and then at $(g,1)$.
Moving the complex scalars through the linear maps gives the pointwise identity

$$
 f(g)\,\sigma(g)Q(1,a)y
 = B\bigl(f_\chi(g)\,\pi(g)P(1,a)x\bigr).
$$

`ContinuousLinearMap.integrable_comp` transports integrability through $B$,
and `ContinuousLinearMap.integral_comp_comm` gives the integral $BSx=BSCy$.
This supplies both remaining clauses of `HasTwistedTraceOn` without any
separate measurability assumption on $f$ or $\chi$.

## Relation to Appendix E

This is the integrated operator calculation underlying two comparisons in
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
For Appendix E.1, (ECR), items (1), (5) and (6) on p. 196,
`CosetTraceTwistStatement.of_sign cosetTraceTwist` gives the sign change
of the coset trace when the twist comes from the nontrivial component
character. For E.5, p. 201, the extension of the twisting character takes
value one on the chosen component representative. The multiplier then
appears entirely in $f_\chi$. The calculation assumes the intertwiner and
the ordinary trace hypothesis. It makes no assertion about packet
correspondences, dual labels or transfer factors.
