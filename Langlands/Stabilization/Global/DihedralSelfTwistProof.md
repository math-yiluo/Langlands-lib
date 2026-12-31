# Exchanging the real summands by an operator of order two

`dihedralSelfTwist` proves
[`DihedralSelfTwistStatement`](DihedralSelfTwist.md) under its
`RealSelfTwist` hypothesis. Fix the place $v$ and write $s_b$ for the
sign of its label $b$. Put
$j=\operatorname{diag}(-1,1)$ and $U=\rho(j)$. Matrix multiplication gives
$j^2=1$ and $jx=\operatorname{dilate}(-1)(x)j$ on the special linear group.
Thus $U$ is involutive. Since $\det j=-1$, the grading relation applied
to a vector $h$ supported at $a$ gives
$$
s_a (Uh)_b=-s_b (Uh)_b.
$$
Consequently a nonzero $b$ component of its image forces $s_b=-s_a$.
Each $V_a$ is nontrivial by irreducibility, so a nonzero image supplies
such a label. Injectivity of the signs makes the label $b=\tau a$ unique
and gives $\tau^2 a=a$. It also implies that $U$ sends all vectors
supported at $a$ to vectors supported at $\tau a$. Projecting $U$ in
both directions between these components therefore gives inverse
continuous linear maps.

In local coordinates let $r=\alpha^{-1}\operatorname{dilate}(-1)\alpha$.
The matrix identity, applied at $\alpha(r(x))$, and the restriction of
$\rho$ to the special linear group give the following relation for the
block $E:V_{\tau b}\to V_b$ of $U$.
$$
 E\pi_{\tau b}(r(x))=\pi_b(x)E.
$$
Push the given local Haar measure to the special linear group, use
`dilate_preserving`, and transport back. This proves that $r$ preserves
the measure without a scalar correction. Let $p$ be the original local
test and suppose the test $q$ satisfies $q(x)=p(r(x))$. Write $A_b(q)$
for its integrated action. Moving $E$ through the integral and changing
variables by $r$ gives
$$
 E A_{\tau b}(p) E^{-1}
 = \int p(r(x)) E \pi_{\tau b}(r(x)) E^{-1}\,dx
 = A_b(q),
$$
where the integrals are evaluated on each vector. This proves
`ExchangesSigns` with the same $\tau$ for every such $q$. Since
$A_{\tau b}(p)$ is trace class, `operatorTraceCyclicity` moves $E$ to
the right of $E^{-1}$ in the trace. The trace at $b$ for $q$ thus equals
the one at $\tau b$ for $p$. Every other factor is unchanged, giving the
product trace identity for each tuple.

Updating a tuple at $v$ twice restores it because $\tau^2=1$. Isolating
the factor at $v$ in the product of signs shows that one update negates
the product. Each sign has square one, so the original product is $1$
or $-1$. Exactly one of the two tuples therefore has type (a)
multiplicity one, and the other has multiplicity zero.
