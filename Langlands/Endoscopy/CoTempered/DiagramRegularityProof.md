# Coefficient regularity through admissible intermediate inductions

`Langlands.Endoscopy.CoTempered.MainDiagram.diagramRegularity` proves
[`DiagramRegularityStatement`](DiagramRegularity.md). It gives the three
coefficient tests in [`Charts.Regular`](DiagramSpecialization.md) from the
six tests in `Intermediate.RegularArrows`, the chart compatibilities and
admissibility of the four intermediate representations at zero.

## Passing to the image

In each [column](MainDiagram.md), the long operator is $i_s q_s$, where
$q_s$ is `quotient` and $i_s$ is `includeImage`. In the chosen charts the
inclusion is the fixed injection $i_0$. On the left this follows by applying
`Intermediate.left` to a vector pulled back by the inverse source chart.
On the right `Intermediate.right` already gives the needed identity.

For an injective linear map $i$ choose a linear left inverse $p$.
A coefficient $\ell(x_s)$ equals $(\ell\circ p)(i x_s)$. This argument in
`analytic_of_inclusion` works because the tests use all algebraic linear
functionals. Applied to $i_0$, it proves regularity of the two quotient
families from regularity of the long operators.

## Composing two families

`Charts.Holomorphic.comp` treats intertwiners $T_s:A_s\to B_s$ and
$S_s:B_s\to C_s$ on section spaces. Write $U_s,V_s,W_s$ for the three
charts from the fibres at zero. For a fixed input $f$ and output functional
$\ell$, set

\[
 x_s=V_s^{-1}T_s U_s f,\qquad
 y_s=\ell\circ W_s^{-1}\circ S_s\circ V_s.
\]

By `Induction.smoothInduced_smooth` some open subgroup $J$ fixes $f$.
For $k\in K\cap J$, equivariance of $U_s$ shows that $k$ fixes $U_s f$.
Intertwining by $T_s$ and equivariance of $V_s$ then show that $k$ fixes
$x_s$. Thus every $x_s$ lies in the same space $D=B_0^{K\cap J}$.
Admissibility of $B_0$ makes $D$ finite dimensional since $K\cap J$ is open.

Choose a basis $(b_j)$ of $D$ with coordinates $b_j^*$. The proof of
`analytic_eval` applies `analytic_of_inclusion` to $D\hookrightarrow B_0$,
so regularity of $T_s$ makes each $b_j^*(x_s)$ analytic at zero. Regularity
of $S_s$ gives the same for $y_s(b_j)$. Hence the composite coefficient

\[
 \ell(W_s^{-1} S_s T_s U_s f) = y_s(x_s)
     = \sum_j b_j^*(x_s)\,y_s(b_j)
\]

is analytic at zero by the product and finite sum rules. The space $D$ may
depend on $f$.

## The three tests

The left path composes `reorder`, `quotient` and `maximal`, in that order.
Its intermediate spaces are the left $P_1$ induction and $I$. The right path
composes `sorted`, the right `reorder` and the right `quotient`, passing
through the translated $P_2$ and right $P_1$ inductions. Applying the
composition lemma twice on each path uses exactly the four admissibility
hypotheses. For the third test, precompose the given functional with the
fixed right inclusion and apply regularity of `maximal` directly.

This is the coefficient argument for Steps 2–4 of Theorem 6.5.1, pp. 115–117,
in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The individual regularity results are hypotheses. The argument makes no claim
about nonvanishing, the scalar correction or regularity of the bottom
operator on its full domain.
