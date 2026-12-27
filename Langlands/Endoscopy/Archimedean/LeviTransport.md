# Positive transport and translation on the target Levi

The conjugacy assertion for elliptic triples in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.2, p. 429, involves changing the representative of a normalizer lift. `Induction.LeviTransportStatement` isolates the left Levi action in the transport step of Waldspurger, *La formule des traces locale tordue*, §2.8, pp. 40–41.

Let $\sigma,\tau$ be unitary representations of the full Levis of $P,Q$. Suppose the split parts act by the exponentials of the given imaginary exponents. Let $a$ be a topological automorphism carrying the first Levi and nilradical subgroup onto the respective second ones. Given a unitary character $\omega$ and a linear isometric equivalence $L$ of the inducing spaces, assume

$$
\tau(a(s)) Lx=\omega(s)L\sigma(s)x
$$

for every element $s$ of the first Levi. Then there is a unique unitary transport $U$ in the sense of `IsLeviTransport`. This means `TransportData.IsTransport` with inducing operator $L$. On the continuous sections with right covariance, transport takes $F$ to the section with value $c\,\omega(x^{-1})L F(x)$ at $a(x)$ for one positive constant $c$.

For a second such transport $V$ with the same character, suppose its automorphism and inducing operator are

$$
b(x)=m a(x)m^{-1},\qquad K=z\,\tau(m)L
$$

for $m$ in the second Levi and $z$ on the unit circle. Then $V=z\,\pi_Q(m)U$, with $\pi_Q$ the normalized induction on the target side. This identity concerns the transport before the ordinary change of parabolic.
