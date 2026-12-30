# The finite cup on a lifted divisor

`Theta.DivisorLift.correction` is an internal cochain comparing the
[finite cup](FiniteCup.md) after [evaluation](ThetaEvaluation.md) with the
product on the divisor $d$. The proof expands the definitions of
`KummerLift.delta` and `CupPairing.contract` and uses the
[norm identity](ThetaDivisor.md).

For a geometric ratio $z$ on the places $W$ over $S$, fix $b\in W$ and put
$$
 B_q(z,x)=\prod_{v\in S}z(q\dot v,b)^{P(q^{-1}x)_v}.
$$
Changing the reference place from $b$ to $b'$ multiplies this product by
$z(b,b')$ raised to the sum of the weights, which is zero. Thus `pair` is
independent of $b$. The formula for the Galois action on ratios now gives
$B_{s q}(\sigma z,x)=\sigma(B_q(z,s^{-1}x))$ for $s$ the image of $\sigma$.

For a ratio cocycle $a$ with chosen $N$-th roots $k(q,r)$, define the
multiplicative functional
$$
 U(q,x)=\prod_{r\in Q} B_{qr}(k(q,r),x).
$$
Let $s,t$ be the images of $\sigma,\tau$ in $Q$. In `delta_prod` one contracts
$$
 \frac{\sigma k(t,r)\,k(s,tr)}{k(st,r)\,k(s,t)}
$$
with $B_{str}$ and multiplies over $r$. The first factor gives
$\sigma(U(t,s^{-1}x))$ by equivariance. Reindexing by $r\mapsto tr$ gives
$U(s,x)$ for the second. In the denominator one obtains $U(st,x)$ and,
by reindexing by $r\mapsto str$ and applying `prod_norm`,
$$
 \prod_{w\in W} k(s,t)(w,b)^{N d(x)_w}
   =\prod_{w\in W} a(s,t)(w,b)^{d(x)_w}.
$$

Write $p(\sigma,\tau)$ for the finite cup and $c(x)$ for the image of
$x$ in the character group of the coefficient group. `char_identityMap`
gives the inverse of the contracted product upon evaluation. Clearing the
denominator proves `char_finiteCup`,
$$
 c(x)(\operatorname{evaluate}(p(\sigma,\tau)))\,U(s,x)\,\sigma(U(t,s^{-1}x))
 =U(st,x)\prod_{w\in W}a(s,t)(w,b)^{d(x)_w}.
$$
