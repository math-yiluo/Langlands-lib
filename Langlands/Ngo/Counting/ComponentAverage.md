# Component averaging for a Frobenius-twisted action groupoid

`Langlands.Ngo.Counting.componentAverage` proves the group-theoretic
`ComponentAverageStatement` of [TwistedPoint](TwistedPoint.md). Write
$U=\ker c$, $U^\sigma=\texttt{FixedKernel}\ c\ \sigma$ and
$M_b=\{m:s(b)\tau(m)=m\}$. The family `selectedPoint` sends $(b,m)$ in
$\coprod_{b\in B}M_b$ to $(m,s(b))$. It is finite by the hypotheses on
$B$ and the sets $M_b$.

## Arrows into the family

Fix any source $(m,p)$. Since $P$ is commutative, $L(h)=h\sigma(h)^{-1}$
is a homomorphism and the target twist of an arrow labelled $h$ is $L(h)p$.
Equivariance of $c$ makes its component
$$
 d(a)=a\,c(p)\,\sigma_B(a)^{-1},\qquad a=c(h).
$$
Thus a label in component $a$ reaches the family precisely when
$L(h)p=s(d(a))$.

In `selectedLabels` we start from $s(a)$. The discrepancy
$s(d(a))/(L(s(a))p)$ lies in $U$, so Lang surjectivity gives $u\in U$
whose image under $L$ is this discrepancy. Set $g(a)=u\,s(a)$. Then
$c(g(a))=a$ and $L(g(a))p=s(d(a))$. For every other such label $h$,
the ratio $h/g(a)$ lies in $U$ and has Lang image $1$, hence belongs to
$U^\sigma$. Conversely $k g(a)$ works for every $k\in U^\sigma$.
The label recovers $a$ by applying $c$, then $k$ by division by $g(a)$.
The only property required of $s$ is $c(s(a))=a$ for every $a$. Frobenius
may permute the components.

`selectedArrows` turns this parametrization into a bijection from
$B\times U^\sigma$ to `ArrowsTo` for the given source. Indeed, a label
with the required target twist determines the target point $h m$, which
satisfies the corresponding fixed point equation by the twisted action.
The target twist determines its index $b$ because $s$ is injective. With
the index and point fixed, equality of labels is equality of arrows.

## Weighted sum

The pair $(1,1)$ gives an arrow to the family from each source. All arrows
are invertible, so every isomorphism class meets the family. Each outgoing
arrow type into it is finite of order $|B|\,|U^\sigma|$. The first clause
of the [groupoid presentation formula](../../CategoryTheory/GroupoidPresentationProof.md)
therefore gives `IsFinite` and evaluates the mass. The invariant weight
on $(m,s(b))$ is $\kappa(c(s(b)))=\kappa(b)$. Splitting the sum by $b$
gives
$$
 \operatorname{weightedCard} =
 \sum_{b\in B}\sum_{m\in M_b}\frac{\kappa(b)}{|B|\,|U^\sigma|}.
$$
The finite fixed kernel contains the identity, so its order is nonzero
in the characteristic-zero coefficient field. Multiplying by this order,
cancelling it and summing the constant weight over $M_b$ yields
$|B|^{-1}\sum_{b\in B}\kappa(b)|M_b|$.
