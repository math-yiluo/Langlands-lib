# Transport of the tame quotient formula

Let $L/K((t))$ and $L'/K'((t))$ have the same finite degree $n$ and
choose tame Laurent coordinates on both. `TameBaseCompatible` for field
maps $f:K\to K'$ and $F:L\to L'$ means that $F$ acts on the base power
series by applying $f$ coefficient by coefficient. In particular it fixes
the base parameter.

`TameTransportStatement` asserts that $F$ preserves order and that the
leading coefficient of an order-zero unit transforms by $f$. It also
transports `tameRepresents`, the test for the class of a tame torus point.
Suppose $s^n=1$, $\zeta^n=1$, and $a$ is coprime to $n$. A map of character
groups $b:X'\to X$ must satisfy $bs'=s^a b$. If $p$ represents the
cocharacter $y$ in the formula with $s,\zeta$, then $F\circ p\circ b$
represents $y\circ b$ in the formula with $s',f(\zeta)^a$.

This is an internal naturality lemma for the local component quotient in
Ngô §3.9. It follows by reindexing the cyclic sum and the root-of-unity
pairing, since the formula tests the leading coefficient only on the kernel
of the cyclic sum. There the order is zero. The two splitting coordinates
may be chosen independently.
