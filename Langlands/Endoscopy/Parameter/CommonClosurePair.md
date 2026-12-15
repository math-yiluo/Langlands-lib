# Artin infinitesimal parameters and geometric Weil–Deligne pairs

Let $E$ be an intermediate field in the common closure of a $p$-adic field
$F$. The Weil group is the fixing subgroup in the base Weil group.
`artinNorm` restricts `padicNorm` from $F$ and `geometricNorm` evaluates the
same norm at the inverse. Thus `geometricNorm_spec` identifies its complex
value with the character used by `CommonClosureWeilDeligne.Pair`. This
restriction uses the base residue cardinality with the base degree.

For a local GL parameter $\varphi$, `artinLambda` is $\lambda_\varphi$ of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Lemma 1.7.3.
`geometricPair` applies `wdPair` with the inverse norm. `artinFactorPair`
dualizes this pair, so its action is contragredient and its monodromy is
negative transpose. This implements the choice of input to geometric
factors suggested by the change of convention in Appendix F.3–F.4.
`artinFactorPair_continuous` supplies continuity of the resulting Weil
action. No compatibility theorem for the local correspondence is assumed
or proved here.

The matrix $S=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$
interchanges the diagonal entries. Consequently $B_\varphi=\varphi(1,S)$
intertwines the underlying action of `geometricPair` with `artinLambda`.
For an intertwiner $g$ between two Artin infinitesimal parameters, the
matrix $B_\psi^{-1}gB_\varphi$ intertwines the two geometric actions.
`artinFactorWeilEquiv` transports it to the lifted coordinates and dualizes
the inverse. This gives the underlying Weil equivalence for comparison of
gamma factors without any intertwining condition on monodromy.
