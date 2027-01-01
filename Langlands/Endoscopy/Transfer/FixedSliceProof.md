# A fixed neighborhood for semisimple descent

`Langlands.Endoscopy.Transfer.Descent.fixedSlice` proves `FixedSliceStatement`.
The same neighborhood controls conjugacy and transport for every compact
set. The compact bound in the quotient can depend on that set.

## A proper matrix realization

Write $\sigma=\operatorname{Int}(p)\theta$. Apply `twistRecurrence` to a
closed linear embedding $\rho$ of the group. In the sequence space of
`Weighted.Unramified.TwistLinearization`, take the span of the initial
segments of the matrix coefficients of $\rho$ along $\sigma$, including
the inverse transpose. The segment length is the degree of the recurrence.
Left multiplication gives a representation $\tau$ on this span. Evaluating
at the segment of the identity and reading coordinate zero recovers both
$\rho(g)$ and its inverse, after transposing the second entry. These
operations are continuous and recover a closed embedding. The matrix map
of $\tau$ is therefore injective and proper. Its continuity follows by
extending the coordinate functionals to the ambient finite dimensional
space.

The restricted shift is surjective and annihilated by a separable polynomial.
It gives an invertible semisimple matrix $S$ implementing $\sigma$ on
$\tau$. The map $i(x)=\tau(xp^{-1})S$ is still injective and proper, sends
$p$ to $S$, and intertwines twisted conjugation with matrix conjugation.

## Recovery and saturation

For $z$ in the full twisted centralizer $C$ of $p$, the matrix $i(zp)$
commutes with $S$. Apply `fixedSelector` at $S$ and compose its continuous
selector with $i$. For $z$ sufficiently close to the identity in $C$, the
resulting function $r$ satisfies

$$
r(g^{-1}zp\theta(g))=i(g^{-1}p\theta(g))
$$

for all $g$, by equivariance. Saturating the open neighborhood under
conjugation by $C$ preserves this formula by a change of conjugator.
If the conjugate on the left equals $wp$ on the slice, apply the formula
also to $w$ and the identity conjugator. Injectivity gives $g\in C$.

For compact $K$, pull $r(K)$ back along $i$ and then along the proper
orbit map on the quotient by the rational points of the neutral
centralizer. The continuous projection of this compact preimage to the
quotient by any larger subgroup contains every transporter coset in the
statement.
