# Cup product with the differential of chosen roots

Kaletha, *Global rigid inner forms*, §3.2, constructs $\Theta_{E,S}$ by
choosing roots of a representative of Tate's class and taking the
unbalanced cup product of their differential with a degree $-1$ cycle.
`KummerLift` treats the cochain step for an arbitrary abelian multiplicative
$G$-module $C$ and a homomorphism $\pi:G\to Q$.

The data are $k:Q\times Q\to C$ with $k(1,r)=1$ and with $a=k^n$
satisfying

$$
 {}^\sigma a(q,r) a(\pi(\sigma),qr)
 = a(\pi(\sigma)q,r) a(\pi(\sigma),q).
$$

If the $n$th power map on $C$ is surjective, `ofSurjective` chooses such
$k$ for any $a$ satisfying this equation and $a(1,r)=1$.
`KummerLift.delta` is the cochain

$$
 f(\sigma,q,r)=\frac{{}^\sigma k(q,r) k(\pi(\sigma),qr)}
 {k(\pi(\sigma)q,r) k(\pi(\sigma),q)}.
$$

Taking $n$th powers gives one by the identity for $a$, so the values
lie in `powerKernel C n`. The differential identity for $f$ follows by
expanding the factors and cancelling in $C$. We also have $f(1,1,r)=1$.

When $Q$ is finite, `KummerLift.cup` applies `CupPairing.cocycle` to
$f$ to produce a normalized two-cocycle. If $\pi$ and the orbit maps on
$C$ are locally constant, so is $f(-,q,r)$ for each $q,r$, giving
continuity of the cup product. This construction takes the powered
cocycle as input and does not identify its arithmetic class.
