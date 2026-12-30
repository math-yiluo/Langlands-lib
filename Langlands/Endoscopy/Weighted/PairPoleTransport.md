# Galois transport of the simple-pole representatives

This calculation for Halleck-Dubé, Lemma 16.21, pp. 159–160, combines
`PairNormalTransport` with the change of root subgroup in `PairPoleStrata`.
Let $L$ be the inertia fixed field and $K$ the integral subgroup of the
Levi over $L$. Write $z$ for the oriented exceptional root value,
$d$ for its coroot and $u_+,u_-$ for the two root parametrizations.

The permutation of roots for the corrected action preserves opposites.
Indeed the induced map on weights is additive and the roots are distinct.
Thus `normalAct_lower` transports $u_-(s)$ to $u_-(t)$ when $\sigma z=z$
and to $u_+(t)$ otherwise. Here $t=c\sigma(s)$ with $\nu(c)=0$, by the
integrality of the normalizer and the root charts. `PoleParameter.transport`
forms this $t$ from a simple pole $s$. Galois invariance of the valuation
shows that $t$ remains a simple pole.

Suppose $\nu(z)=1$ and $\nu(s)=-1$. When the roots are exchanged, the
exceptional factor is $d(z)$. The upper-to-lower formula gives

$$d(z)u_+(t)K=d(zt)u_-(t)K.$$

Since $\nu(zt)=0$, the diagonal correction is integral. When the roots
are fixed we take the correction to be one. This proves `transport_lower`.

For the full translate of $a u_-(s)$, the integral normalizer can be
dropped on the right. The remaining torus factor is the product of the
class offset, the transported $a$, and the diagonal correction above.
The torus projection for lower representatives now gives
`integral_of_lower`. A fixed coset forces $a^{-1}$ times the offset
times the transported $a$ to be integral. The analogous formula for a
torus representative retains the exceptional factor.
