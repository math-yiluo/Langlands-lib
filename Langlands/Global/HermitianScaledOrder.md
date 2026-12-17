# Weighted congruence levels in a scaled order

The additive subgroup `frameScaledOrder O M` consists of the multiples
$Mx$ for $x$ in the subring $O$. Suppose $O$ is stable under $\sigma$,
$a$ is a symmetric unit and $da^{-1}\in O$. For a scalar $c$ satisfying
$c+c=1$ and natural numbers with $2Nd\mid M$,
`frameOrderLevel_of_dvd` gives `IsFrameOrderLevel` for this subgroup
with contracting scalar $N$.

Indeed write $M=2Ndk$. If $dt\in O$ and $u,v\in O$, then
\[
 c(Mu)t(Mv) = N M\bigl(u(dk t)v\bigr) \in N(MO).
\]
The proof checks the scalar identity in the commutative base ring.
Taking $t=1$ and $t=a^{-1}$ supplies the two required inclusions.
The involution is additive and commutes with integer multiples.

`complementFrameTwist_scaledOrder` derives the lattice conditions of
`IsComplementFrameTwist` from preservation of $O$ by the idempotent and
membership of the twisting unit and its inverse in $O$. This follows
by moving the integer scalar through both actions.

For the rational origin of $d$, `exists_nsmul_mem_order` proves that
every element of the rational span of a full order has a positive
integer multiple in the order. Induction over the span multiplies
denominators for sums and uses `Rat.den_mul_eq_num` for rational
scalar multiples.
