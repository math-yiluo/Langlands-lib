# The generic action in the connected split wing

`Langlands.Endoscopy.Tempered.wingGenericAction` proves
[`WingGenericActionStatement`](WingGenericActionStatement.md) at all six
universe levels. The connected Levi has only general linear blocks. A signed
permutation may move the final hyperbolic pair, including the case where
the last cut of $c$ is $m$ and the completed flag adds a $GL_1$ block.

The result concerns the generic-action hypothesis preceding Theorem D.2.1
of AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, pp. 181–182. It uses the paired
operator convention of §1.10, p. 30. Lemma 6.3.1, pp. 106–107, motivates
the comparison on product tests in the maximal parabolic case. Here the
comparison uses GL cycles and assumes the product identity `paired` on one
inducing class. The Whittaker equation is the connected case of Theorem
1.8.1(1), p. 27, and remains a hypothesis. As in the connected calculation
of Remark D.2.2, the proof uses only the special orthogonal group. It
asserts no action on a disconnected enlargement of the Levi.

## The completed blocks and the restricted character

At position zero of cycle $i$, the width hypothesis identifies $n_i$ with
the difference of two endpoints. It is bounded by the upper endpoint, so
$n_i\le m+1<2(m+1)$. The lemma `wingOrder` applies `blockRegrouping` to
the signed action $D$ with the continuous pinned GL involutions over the
ground field. Only the positive exponent $l$ with $D^l=1$ is needed from
this application. The cycle coordinates and the regrouping $\beta$ used
below are those supplied in the statement.

Write $\delta=w.\mathrm{levi}$ and $\alpha=\beta\circ e^{-1}$. Iterating
$\delta e=eD$ and using surjectivity of $e$ gives $\delta^l=1$. The same
relation and the hypothesis on $\beta$ give
$\alpha(\delta h)_i=\theta_i(\alpha(h)_i)$.

For each $i$, compose the given unipotent axis with $e$. The wing clause
of `evenWhittakerRestriction` puts its image in $U_0=U\cap M$ and evaluates
the restricted character as the product of the block characters. Thus the
resulting homomorphism $\iota_i:N_i\to U_0$ satisfies both
$\alpha(\iota_i(h))=\operatorname{mulSingle}_i(h)$ and
$\chi_0(\iota_i(h))=\xi_i(h)$.

## The tensor formula and independence of the lift

For every cycle, `cycleNormalization` gives a match for every test and an
extension $T_i$ realizing the matched values by twisted traces. It fixes
every $(N_i,\xi_i)$-functional. Choose these operators once for all lifts.

`leviNormalization` needs a distinguished index for its weighted sum.
Take the cycle containing the endpoint $m+1$, which exists because the
completed cuts include $m+1$. This choice imposes no fixed-point condition
on the endpoint. Use `Unit` for the set of inducing classes and set both
weights to one. The sum at the distinguished index reduces to the same
single-cycle identity as at every other index. The Levi sum reduces to
`paired` on the tests pulled back by $\alpha$, with the given product
measure identity. Hence for any lift inducing $\delta$ and any paired map
$A'$ for it, `leviNormalization` gives

$$
b(A'y)=\left(\bigotimes_i T_i\right)b(y).
$$

Its functional conclusion uses the axes $\iota_i$ and the invariance of
all factor functionals to give $\omega\circ A'=\omega$ for every
$(U_0,\chi_0)$-functional. Apply this first to $A$. For a second lift with
the same signed action, the two Levi automorphisms agree on every $e(a)$,
hence everywhere. Applying the tensor formula again and using injectivity
of $b$ gives equality of the underlying linear maps.

## Generic summands of the induction

When the induced Whittaker space is nonzero, take the two rank-one
hypotheses, the common nonzero Levi functional $\omega$, and the Jacquet
values $\Omega,\Omega_w$ supplied in the statement. The even orthogonal
open-cell results give the two closed subgroups, the open embedding and
the open character kernel. Smoothness of the twisted inflation follows
from admissibility of $\pi$ by pullback along $\delta^{-1}$ and the
continuous parabolic projection.

Using $\omega\circ A=\omega$ and the target rank-one hypothesis,
`jacquetValue_comp_map` compares the Jacquet values at zero and gives
$\Omega\circ P.\mathrm{map}(A)=\Omega_w$. The assumed equation
$\Omega_w\circ R=\Omega$ therefore makes the self-map preserve the
nonzero functional $\Omega$. With the source rank-one hypothesis,
`selfMapFixesGeneric` yields pointwise fixation of the image of every
generic summand in the given splitting.

The cited PDF is `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
